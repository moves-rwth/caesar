use std::{ops::DerefMut, process::ExitCode, sync::Arc, time::Instant};

use clap::Args;

use crate::{
    ast::FileId,
    driver::{
        commands::{
            mk_cli_server,
            model_check::run_model_checking,
            options::{
                DebugOptions, InputOptions, LanguageServerOptions, ModelCheckingOptions,
                OptimizationOptions, ResourceLimitOptions, SliceOptions,
            },
            print_timings,
        },
        core_verify::{CoreVerifyTask, lower_core_verify_task},
        error::{CaesarError, finalize_caesar_result},
        front::{SourceUnit, parse_and_tycheck},
        item::Item,
        quant_proof::lower_quant_prove_task,
        smt_proof::{VerificationGoal, run_smt_prove_task, set_global_z3_params},
    },
    resource_limits::{LimitsRef, await_with_resource_limits},
    servers::{Server, SharedServer},
};

#[derive(Debug, Default, Args)]
pub struct VerifyCommand {
    #[command(flatten)]
    pub input_options: InputOptions,

    #[command(flatten)]
    pub rlimit_options: ResourceLimitOptions,

    #[command(flatten)]
    pub model_checking_options: ModelCheckingOptions,

    #[command(flatten)]
    pub opt_options: OptimizationOptions,

    #[command(flatten)]
    pub lsp_options: LanguageServerOptions,

    #[command(flatten)]
    pub slice_options: SliceOptions,

    #[command(flatten)]
    pub debug_options: DebugOptions,
}

pub async fn run_verify_command(options: VerifyCommand) -> ExitCode {
    let (user_files, server) = match mk_cli_server(&options.input_options) {
        Ok(value) => value,
        Err(value) => return value,
    };
    let options = Arc::new(options);
    let verify_result = verify_files(&options, &server, user_files).await;

    if options.debug_options.timing {
        print_timings();
    }

    finalize_caesar_result(server, &options.rlimit_options, verify_result)
}

/// Verify a list of `user_files`. The `options.files` value is ignored here.
pub async fn verify_files(
    options: &Arc<VerifyCommand>,
    server: &SharedServer,
    user_files: Vec<FileId>,
) -> Result<bool, CaesarError> {
    verify_files_with_limits(options, server, user_files, make_limits_ref(options)).await
}

pub async fn verify_files_with_limits(
    options: &Arc<VerifyCommand>,
    server: &SharedServer,
    user_files: Vec<FileId>,
    limits_ref: LimitsRef,
) -> Result<bool, CaesarError> {
    let handle = |limits_ref: LimitsRef| {
        let options = options.clone();
        let server = server.clone();
        let user_files = user_files.clone();
        tokio::task::spawn_blocking(move || {
            // execute the verifier with a larger stack size of 50MB. the
            // default stack size might be quite small and we need to do quite a
            // lot of recursion.
            let stack_size = 50 * 1024 * 1024;
            stacker::maybe_grow(stack_size, stack_size, move || {
                let mut server = server.lock().unwrap();
                let result =
                    verify_files_sync(&options, limits_ref, server.deref_mut(), &user_files);
                server.flush_pending_results();
                result
            })
        })
    };
    // Unpacking lots of Results with `.await??` :-)
    await_with_resource_limits(limits_ref, handle).await??
}

/// Synchronously verify the given source code. This is used for tests. The
/// `--werr` option is enabled by default.
#[cfg(test)]
pub(crate) fn verify_test(source: &str) -> (Result<bool, CaesarError>, crate::servers::TestServer) {
    verify_test_with_werr(source, true)
}

#[cfg(test)]
pub(crate) fn verify_test_with_werr(
    source: &str,
    werr: bool,
) -> (Result<bool, CaesarError>, crate::servers::TestServer) {
    use crate::ast::SourceFilePath;

    let mut options = VerifyCommand::default();
    options.input_options.werr = werr;

    let mut server = crate::servers::TestServer::new(&options);
    let file_id = server
        .get_files_internal()
        .lock()
        .unwrap()
        .add(SourceFilePath::Builtin, source.to_owned())
        .id;

    let options = Arc::new(options);
    let limits_ref = LimitsRef::new(None, None);
    let res = verify_files_sync(&options, limits_ref, &mut server, &[file_id]);
    (res, server)
}

#[cfg(test)]
pub(crate) fn single_desugar_test(source: &str) -> Result<String, CaesarError> {
    single_desugar_test_with_werr(source, true).0
}

#[cfg(test)]
pub(crate) fn single_desugar_test_with_werr(
    source: &str,
    werr: bool,
) -> (Result<String, CaesarError>, crate::servers::TestServer) {
    use crate::ast::SourceFilePath;

    use crate::driver::front::parse_and_tycheck;

    let mut options = VerifyCommand::default();
    options.input_options.werr = werr;

    let mut server = crate::servers::TestServer::new(&options);
    let file_id = server
        .get_files_internal()
        .lock()
        .unwrap()
        .add(SourceFilePath::Builtin, source.to_owned())
        .id;

    let result = (|| {
        let (module, tcx) = parse_and_tycheck(
            &options.input_options,
            &options.debug_options,
            &mut server,
            &[file_id],
        )?;

        assert_eq!(module.items.len(), 1);

        let module = module.apply_encodings(&tcx, &mut server)?;

        Ok(module.to_string())
    })();
    (result, server)
}

/// Synchronously verify the given files.
pub fn verify_files_sync(
    options: &VerifyCommand,
    limits_ref: LimitsRef,
    server: &mut dyn Server,
    user_files: &[FileId],
) -> Result<bool, CaesarError> {
    let (mut module, mut tcx) = parse_and_tycheck(
        &options.input_options,
        &options.debug_options,
        server,
        user_files,
    )?;

    // Register all relevant source units with the server
    module.register_with_server(server)?;

    // explain high-level HeyVL if requested
    if options.lsp_options.explain_vc {
        module.explain_high_level_vc(&tcx, &limits_ref, server)?;
    }

    // write to JANI if requested
    run_model_checking(
        &options.model_checking_options,
        &mut module,
        server,
        &limits_ref,
        &tcx,
        false,
    )?;

    // Visit every source unit and check possible cases of unsoundness
    // based on the provided calculus annotations
    module.check_calculus_rules(&mut tcx)?;

    let mut module = module.apply_encodings(&tcx, server)?;

    if options.debug_options.print_core_procs {
        println!("HeyVL verification task with generated procs:");
        println!("{module}");
    }

    // If `--no-verify` is set and we don't need to print SMT-LIB or explain the
    // core VC, we can return early.
    if options.debug_options.no_verify
        && !options.lsp_options.explain_core_vc
        && !options.debug_options.z3_probe
        && !options.debug_options.print_smt
        && !options.debug_options.print_core
        && !options.debug_options.print_core_procs
        && options.debug_options.smt_dir.is_none()
    {
        return Ok(true);
    }

    // generate dependency graph to determine which declarations are needed for
    // the SMT translation later
    let mut depgraph = module.generate_depgraph(&options.opt_options.function_encoding)?;

    let num_units: usize = module
        .items
        .iter()
        .map(|item| usize::from(item.soundness.is_some()) + item.obligations.len())
        .sum();
    if options.debug_options.z3_trace && num_units > 1 {
        tracing::warn!(
            "Z3 tracing is enabled with multiple verification units. Intermediate tracing results will be overwritten."
        );
    }

    // set requested global z3 options
    set_global_z3_params(options, &limits_ref);

    let mut num_proven: usize = 0;
    let mut num_failures: usize = 0;
    let mut num_conditional: usize = 0;

    let mut check = |unit: Item<SourceUnit>, goal: VerificationGoal| -> Result<bool, CaesarError> {
        limits_ref.check_limits()?;
        let mut verify_unit = unit
            .flat_map(|unit| CoreVerifyTask::from_source_unit(unit, &mut depgraph))
            .expect("only units with a body are scheduled for verification");
        let (name, mut verify_unit) = verify_unit.enter_with_name();

        // Set the current unit as ongoing
        server.set_ongoing_unit(name)?;

        // Lowering the core verify task to a quantitative prove task: applying
        // spec call desugaring, preparing slicing, and verification condition
        // generation.
        let (vc_expr, slice_vars) = lower_core_verify_task(
            &mut tcx,
            name,
            options,
            &limits_ref,
            server,
            &mut verify_unit,
        )?;

        // Lowering the quantitative task to a Boolean one. This contains (lazy)
        // unfolding, quantifier elimination, and various optimizations
        // (depending on options).
        let vc_is_valid = lower_quant_prove_task(options, &limits_ref, &mut tcx, name, vc_expr)?;

        // Running the SMT prove task: translating to Z3, running the solver.
        let result = run_smt_prove_task(
            options,
            &limits_ref,
            &tcx,
            &depgraph,
            name,
            server,
            slice_vars,
            vc_is_valid,
            goal,
        )?;
        if result.verified() {
            num_proven += 1;
        } else if result.conditional_proof() {
            num_conditional += 1;
        } else {
            num_failures += 1;
        }
        Ok(result.verified())
    };

    for item in module.items {
        let Some(soundness) = item.soundness else {
            continue;
        };
        let mut unproved = Vec::new();
        // check every premise, even if an earlier one failed
        for obligation in item.obligations {
            let name = obligation
                .proc_with_body()
                .expect("proof rules generate procedures with bodies")
                .borrow()
                .name;
            if !check(obligation, VerificationGoal::SideCondition(name))? {
                unproved.push(name);
            }
        }
        check(
            item.source,
            VerificationGoal::Procedure {
                soundness,
                unproved,
            },
        )?;
    }

    let success = num_failures == 0 && num_conditional == 0;
    if !options.lsp_options.language_server {
        println!();
        let ending = if success { " veni, vidi, vici!" } else { "" };
        print!("{num_proven} verified, {num_failures} failed");
        if num_conditional > 0 {
            print!(", {num_conditional} incomplete");
        }
        println!(".{ending}");
    }

    Ok(success)
}

pub fn make_limits_ref(options: &VerifyCommand) -> LimitsRef {
    LimitsRef::new(
        Some(Instant::now() + options.rlimit_options.timeout()),
        Some(options.rlimit_options.mem_limit()),
    )
}
