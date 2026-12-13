//! The part of the driver that runs the frontend of Caesar: parsing, resolving,
//! type checking, and desugaring.

use std::{
    fmt::{self, Display, Formatter},
    fs::create_dir_all,
    ops::DerefMut,
    path::PathBuf,
};

use ariadne::ReportKind;
use regex::Regex;
use tracing::{info_span, instrument, trace};

use crate::{
    ast::{
        Block, DeclKind, DeclRef, Diagnostic, Direction, ExprBuilder, FileId, Files, ProcDecl,
        SourceFilePath, Span, StoredFile, TyKind, visit::VisitorMut,
    },
    depgraph::DepGraph,
    driver::{
        commands::options::{
            DebugOptions, FunctionEncodingOption, InputOptions, ModelCheckingOptions,
        },
        error::CaesarError,
        item::{Item, SourceUnitName},
    },
    front::{
        parser::{self, ParseError, ParserMode},
        resolve::Resolve,
        tycheck::Tycheck,
    },
    intrinsic::{
        annotations::init_calculi, distributions::init_distributions, list::init_lists,
        pow::init_pow,
    },
    mc,
    pretty::{Doc, SimplePretty},
    procs::monotonicity::MonotonicityVisitor,
    proof_rules::{
        calculus::{CalculusVisitor, ProcSoundness, find_recursive_procs},
        encode_body, init_encodings,
    },
    resource_limits::LimitsRef,
    servers::Server,
    slicing::init_slicing,
    tyctx::TyCtx,
    vc::explain::{explain_decl_vc, explain_raw_vc},
};

/// The first steps of running Caesar: parsing and type checking. This will
/// create a new [`TyCtx`] (using [`init_tcx`] with all default built-in
/// declarations) and will populate a new module with the parsed items.
///
/// If provided, the `--filter` option will be applied to top-level
/// verification targets.
pub fn parse_and_tycheck(
    input_options: &InputOptions,
    debug_options: &DebugOptions,
    server: &mut dyn Server,
    user_files: &[FileId],
) -> Result<(Module, TyCtx), CaesarError> {
    let mut module = Module::new();
    for file_id in user_files {
        let file = server.get_file(*file_id).unwrap();
        let new_units = module
            .parse(&file, input_options.raw, input_options.parser_mode)
            .map_err(|parse_err| parse_err.diagnostic())?;

        // Print the result of parsing if requested
        if debug_options.print_parsed {
            println!("{}: Parsed file:\n", file.path);
            for unit in new_units {
                println!("{unit}");
            }
        }
    }

    let files = server.get_files_internal();
    let mut files = files.lock().unwrap();
    let mut tcx = init_tcx(&mut files);
    drop(files);

    let mut resolve = Resolve::new(&mut tcx);
    module.resolve(&mut resolve)?;
    let mut tycheck = Tycheck::new(&mut tcx);
    module.tycheck(&mut tycheck, server)?;

    // filter if requested
    if let Some(filter) = &input_options.filter {
        module.filter(filter)?;
    };

    Ok((module, tcx))
}

/// A module is a list of [`SourceUnit`]s, usually coming from one input file.
#[derive(Debug)]
pub struct Module {
    pub items: Vec<Item<SourceUnit>>,
}

impl Module {
    pub fn new() -> Self {
        Module { items: vec![] }
    }

    /// Add new source units, and return a mutable reference to the added items.
    fn extend(
        &mut self,
        iter: impl IntoIterator<Item = Item<SourceUnit>>,
    ) -> &mut [Item<SourceUnit>] {
        let old_items_len = self.items.len();
        self.items.extend(iter);
        &mut self.items[old_items_len..]
    }

    /// Parse a file and add the contents to this module.
    pub fn parse(
        &mut self,
        file: &StoredFile,
        raw: bool,
        parser_mode: ParserMode,
    ) -> Result<&mut [Item<SourceUnit>], ParseError> {
        if raw {
            let block =
                info_span!("parse", path=%file.path.to_string_lossy(), raw=raw).in_scope(|| {
                    if parser_mode == ParserMode::Both {
                        parser::parse_raw(file.id, &file.source)
                    } else {
                        parser::parse_raw_with_mode(file.id, &file.source, parser_mode)
                    }
                })?;
            let name = SourceUnitName::new(&file.path, None, block.span);
            let item = Item::new(name, SourceUnit::Raw(block));
            Ok(self.extend(std::iter::once(item)))
        } else {
            let decls =
                info_span!("parse", path=%file.path.to_string_lossy(), raw=raw).in_scope(|| {
                    let decls = if parser_mode == ParserMode::Both {
                        parser::parse_decls(file.id, &file.source)?
                    } else {
                        parser::parse_decls_with_mode(file.id, &file.source, parser_mode)?
                    };
                    trace!(n = decls.len(), "source units parsed");
                    Ok(decls)
                })?;
            let items = decls.into_iter().map(|decl| {
                Item::new(
                    SourceUnitName::new(
                        &file.path,
                        Some(decl.name().name.to_owned()),
                        decl.name().span,
                    ),
                    SourceUnit::Decl(decl),
                )
            });
            Ok(self.extend(items))
        }
    }

    /// Run forward resolution, then resolution on all source units.
    pub fn resolve(&mut self, resolve: &mut Resolve) -> Result<(), CaesarError> {
        for source_unit in &mut self.items {
            source_unit.enter_mut().forward_declare(resolve)?;
        }
        for source_unit in &mut self.items {
            source_unit.enter_mut().resolve(resolve)?;
        }
        Ok(())
    }

    /// Type check and monotonictiy check all source units.
    pub fn tycheck(
        &mut self,
        tycheck: &mut Tycheck,
        server: &mut dyn Server,
    ) -> Result<(), CaesarError> {
        for source_unit in &mut self.items {
            let mut source_unit = source_unit.enter_mut();
            source_unit.tycheck(tycheck)?;

            let monotonicity_res = source_unit.check_monotonicity();
            if let Err(err) = monotonicity_res {
                server.add_or_throw_diagnostic(err)?;
            }
        }
        Ok(())
    }

    /// Filter top-level verification targets based on a regular expression.
    ///
    /// Returns an error if the filter is not a valid regular expression.
    pub fn filter(&mut self, filter: &str) -> Result<(), CaesarError> {
        let filter = Regex::new(filter)
            .map_err(|err| CaesarError::UserError(format!("Invalid filter regex: {err}").into()))?;
        self.items.retain(|source_unit| {
            !source_unit.is_verification_target()
                || filter.is_match(&source_unit.name().to_string())
        });
        Ok(())
    }

    pub fn register_with_server(&mut self, server: &mut dyn Server) -> Result<(), CaesarError> {
        for source_unit in &mut self.items {
            server.register_source_unit(source_unit)?;
        }
        Ok(())
    }

    /// Keep each procedure together with the premises of its loop summaries.
    pub fn apply_encodings(
        self,
        tcx: &TyCtx,
        server: &mut dyn Server,
    ) -> Result<EncodedModule, CaesarError> {
        let mut items = Vec::with_capacity(self.items.len());
        for mut source in self.items {
            let encoding = match &mut *source.enter_mut() {
                SourceUnit::Decl(DeclKind::ProcDecl(decl)) => {
                    let proc = decl.borrow();
                    let mut body = proc.body.borrow_mut();
                    body.as_mut()
                        .map(|b| encode_body(tcx, Some(&proc), b))
                        .transpose()?
                }
                SourceUnit::Raw(block) => Some(encode_body(tcx, None, block)?),
                _ => None,
            };
            let mut obligations = vec![];
            let soundness = if let Some(encoding) = encoding {
                for diagnostic in encoding.diagnostics {
                    server.add_or_throw_diagnostic(diagnostic)?;
                }
                for decl in encoding.obligations {
                    let mut check = SourceUnit::from_generated_decl(decl, source.name().span());
                    server.register_source_unit(&mut check)?;
                    obligations.push(check);
                }
                Some(encoding.soundness)
            } else {
                None
            };
            items.push(EncodedUnit {
                source,
                obligations,
                soundness,
            });
        }
        Ok(EncodedModule { items })
    }

    /// Explain high-level verification conditions.
    pub fn explain_high_level_vc(
        &mut self,
        tcx: &TyCtx,
        limits_ref: &LimitsRef,
        server: &mut dyn Server,
    ) -> Result<(), CaesarError> {
        for source_unit in &mut self.items {
            source_unit
                .enter_mut()
                .explain_vc(tcx, server, limits_ref)?;
        }
        Ok(())
    }

    /// Check the calculus rules: whether correct proof rules are compatible
    /// with the calculus annotation if provided.
    pub fn check_calculus_rules(&mut self, tcx: &mut TyCtx) -> Result<(), CaesarError> {
        // Find potentially 'recursive' (co)procs i.e. (co)procs that contain a proc call which might result in a recursive loop.
        let recursive_procs = find_recursive_procs(tcx, self);

        let mut visitor = CalculusVisitor::new(tcx, recursive_procs);
        for source_unit in &mut self.items {
            match source_unit.enter_mut().deref_mut() {
                SourceUnit::Decl(decl) => visitor.visit_decl(decl),
                SourceUnit::Raw(block) => visitor.visit_block(block),
            }
            .map_err(|ann_err| ann_err.diagnostic())?;
        }
        Ok(())
    }
}

/// A source unit after loop encoding.
/// Only procedures with bodies and raw blocks have a verification goal.
pub struct EncodedUnit {
    pub source: Item<SourceUnit>,
    pub obligations: Vec<Item<SourceUnit>>,
    pub soundness: Option<ProcSoundness>,
}

pub struct EncodedModule {
    pub items: Vec<EncodedUnit>,
}

impl EncodedModule {
    /// Generate a dependency graph for this module. This is used to determine
    /// which declarations are needed for the SMT translation later.
    ///
    /// TODO: This partially overlaps with the analysis done for checking
    /// calculus rules, and one should really refactor that :)
    pub fn generate_depgraph(
        &mut self,
        opt_options: &FunctionEncodingOption,
    ) -> Result<DepGraph, CaesarError> {
        let mut depgraph = DepGraph::new(opt_options.axiom_instantiation());
        for item in &mut self.items {
            item.source.enter_mut().populate_depgraph(&mut depgraph)?;
            for obligation in &mut item.obligations {
                obligation.enter_mut().populate_depgraph(&mut depgraph)?;
            }
        }
        Ok(depgraph)
    }
}

impl Display for EncodedModule {
    fn fmt(&self, f: &mut Formatter) -> std::fmt::Result {
        for item in &self.items {
            writeln!(f, "{}", item.source)?;
        }
        for obligation in self.items.iter().flat_map(|item| &item.obligations) {
            writeln!(f, "{obligation}")?;
        }
        Ok(())
    }
}

/// Create a new [`TyCtx`] initialized with all of the built-ins that we usually
/// have. Will create new internal files for some stuff.
pub fn init_tcx(files: &mut Files) -> TyCtx {
    let mut tcx = TyCtx::new(TyKind::EUReal);
    init_calculi(files, &mut tcx);
    init_encodings(files, &mut tcx);
    init_distributions(files, &mut tcx);
    init_lists(files, &mut tcx);
    init_pow(&mut tcx);
    init_slicing(&mut tcx);
    tcx
}

/// A unit of source code that can be independently type-checked and verified.
/// It is either a declaration or just a series of raw HeyVL statements.
#[derive(Debug)]
pub enum SourceUnit {
    Decl(DeclKind),
    Raw(Block),
}

impl SourceUnit {
    /// A procedure declaration with a body to verify.
    pub fn proc_with_body(&self) -> Option<&DeclRef<ProcDecl>> {
        match self {
            Self::Decl(DeclKind::ProcDecl(proc)) if proc.borrow().body.borrow().is_some() => {
                Some(proc)
            }
            _ => None,
        }
    }

    fn is_verification_target(&self) -> bool {
        matches!(
            self,
            SourceUnit::Decl(DeclKind::ProcDecl(_)) | SourceUnit::Raw(_)
        )
    }

    /// Return a new generated source unit (with [`SourceFilePath::Generated`])
    /// for the given declaration and span in an [`Item`].
    pub fn from_generated_decl(decl: DeclKind, span: Span) -> Item<SourceUnit> {
        Item::new(
            SourceUnitName::new(
                &SourceFilePath::Generated,
                Some(decl.name().name.to_owned()),
                span,
            ),
            SourceUnit::Decl(decl),
        )
    }

    /// The span where to report diagnostics.
    pub fn diagnostic_span(&self) -> Span {
        match self {
            SourceUnit::Decl(decl) => decl.name().span,
            SourceUnit::Raw(block) => block.span,
        }
    }

    fn visit_mut<V: VisitorMut>(&mut self, visitor: &mut V) -> Result<(), V::Err> {
        match self {
            SourceUnit::Decl(decl) => visitor.visit_decl(decl),
            SourceUnit::Raw(block) => visitor.visit_block(block),
        }
    }

    /// Forward declare top-level declarations.
    #[instrument(skip(self, resolve))]
    fn forward_declare(&self, resolve: &mut Resolve) -> Result<(), CaesarError> {
        if let SourceUnit::Decl(decl) = self {
            resolve
                .declare(decl.clone())
                .map_err(|resolve_err| resolve_err.diagnostic())?;
        }
        Ok(())
    }

    /// Resolve all identifiers.
    #[instrument(skip(self, resolve))]
    fn resolve(&mut self, resolve: &mut Resolve) -> Result<(), CaesarError> {
        // Raw source units get their own subscope
        let res = match self {
            SourceUnit::Decl(decl) => resolve.visit_decl(decl),
            SourceUnit::Raw(block) => resolve.with_subscope(|resolve| resolve.visit_block(block)),
        };
        Ok(res.map_err(|resolve_err| resolve_err.diagnostic())?)
    }

    /// Type-check the resolved unit.
    #[instrument(skip(self, tycheck))]
    fn tycheck(&mut self, tycheck: &mut Tycheck) -> Result<(), CaesarError> {
        Ok(self
            .visit_mut(tycheck)
            .map_err(|ty_err| ty_err.diagnostic())?)
    }

    /// Check procedures for monotonicity.
    #[instrument(skip(self))]
    fn check_monotonicity(&mut self) -> Result<(), Diagnostic> {
        if let SourceUnit::Decl(decl_kind) = self
            && let DeclKind::ProcDecl(decl_ref) = decl_kind
        {
            let mut visitor = MonotonicityVisitor::new(decl_ref.clone());
            visitor
                .visit_decl(decl_kind)
                .map_err(|err| err.diagnostic())?;
        }
        Ok(())
    }

    /// Explain high-level verification conditions.
    pub fn explain_vc(
        &self,
        tcx: &TyCtx,
        server: &mut dyn Server,
        limits_ref: &LimitsRef,
    ) -> Result<(), CaesarError> {
        let explanation = match self {
            SourceUnit::Decl(decl) => explain_decl_vc(tcx, decl, limits_ref),
            SourceUnit::Raw(block) => {
                let builder = ExprBuilder::new(Span::dummy_span());
                let post = builder.top_lit(tcx.spec_ty());
                explain_raw_vc(tcx, block, post, Direction::Down, limits_ref).map(Some)
            }
        };
        match explanation {
            Ok(Some(explanation)) => server.add_vc_explanation(explanation),
            Ok(None) => Ok(()),
            Err(CaesarError::Diagnostic(diagnostic)) => {
                server.add_diagnostic(diagnostic.with_kind(ReportKind::Warning))
            }
            Err(err) => Err(err),
        }
    }

    /// Encode the source unit as a JANI file if requested.
    pub fn write_to_jani_if_requested(
        &self,
        options: &ModelCheckingOptions,
        tcx: &TyCtx,
    ) -> Result<Option<PathBuf>, CaesarError> {
        if let Some(jani_dir) = &options.jani_dir {
            match self {
                SourceUnit::Decl(decl) => {
                    if let DeclKind::ProcDecl(decl_ref) = decl {
                        let jani_model = mc::proc_to_model(options, tcx, &decl_ref.borrow())
                            .map_err(|err| CaesarError::Diagnostic(err.diagnostic()))?;
                        let file_path = jani_dir.join(format!("{}.jani", decl.name()));
                        create_dir_all(file_path.parent().unwrap())?;
                        std::fs::write(&file_path, jani::to_string(&jani_model))?;
                        Ok(Some(file_path))
                    } else {
                        Ok(None)
                    }
                }
                SourceUnit::Raw(_) => panic!("raw code not supported with --jani-dir"),
            }
        } else {
            Ok(None)
        }
    }

    /// If this is a declaration, add the dependencies to the [DepGraph].
    pub fn populate_depgraph(&mut self, depgraph: &mut DepGraph) -> Result<(), CaesarError> {
        assert!(depgraph.current_deps.is_empty());
        match self {
            SourceUnit::Decl(decl) => depgraph
                .visit_decl(decl)
                .map_err(|e| CaesarError::Diagnostic(e.diagnostic())),
            SourceUnit::Raw(_block) => Ok(()),
        }
    }
}

impl SimplePretty for SourceUnit {
    fn pretty(&self) -> Doc {
        match self {
            SourceUnit::Raw(block) => block.pretty(),
            SourceUnit::Decl(decl) => decl.pretty(),
        }
    }
}

impl fmt::Display for SourceUnit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.pretty().render_fmt(80, f)
    }
}
