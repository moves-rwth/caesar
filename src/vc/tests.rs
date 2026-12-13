//! Prove equality with the expected VC by checking both bounds for arbitrary f.

use crate::{
    ast::{FileId, SourceFilePath},
    driver::{
        commands::verify::{VerifyCommand, verify_files_sync, verify_test},
        front::{SourceUnit, parse_and_tycheck},
    },
    resource_limits::LimitsRef,
    servers::TestServer,
};

use super::explain::explain_decl_vc;

#[test]
fn test_validate_vc_semantics() {
    for direction in ["proc", "coproc"] {
        let source = format!(
            "{direction} main(f: EUReal) -> () pre ite(f == ∞, ∞, 0) post f {{ validate }}"
        );
        assert!(verify_test(&source).0.unwrap(), "{source}");
    }
}

#[test]
fn test_covalidate_vc_semantics() {
    for direction in ["proc", "coproc"] {
        let source = format!(
            "{direction} main(f: EUReal) -> () pre ite(f == 0, 0, ∞) post f {{ covalidate }}"
        );
        assert!(verify_test(&source).0.unwrap(), "{source}");
    }
}

#[test]
fn printed_vc_round_trips() {
    use crate::{
        ast::{ExprBuilder, Span, TyKind},
        tyctx::TyCtx,
    };

    let b = ExprBuilder::new(Span::dummy_span());
    let fraction = b.frac_lit(num::BigRational::new(3.into(), 4.into()));
    let vc = b.implies(b.infinity_lit(), fraction);
    let doc = vc.pretty_heyvl(&TyCtx::new(TyKind::EUReal));
    for width in [usize::MAX, 16] {
        let post = doc.pretty(width);
        let check = format!("proc check() -> () pre 1 post [({post}) == 0.75] {{}}");
        assert!(verify_test(&check).0.unwrap(), "{check}");
    }
}

#[test]
fn substitutions_and_signed_subtraction() {
    let source = "proc check(x: UInt, y: UInt) -> () pre 1 post [
        let(x, 2, x + 1) == (x + 1)[x -> 2] &&
        (x < y)[x -> y, y -> x] == (y < x) &&
        (x < y)[x -> y][y -> x] == (x < x) &&
        cast(Int, 0) - 1 < 0 && cast(Int, 0 - 1) == 0
    ] {}";
    assert!(verify_test(source).0.unwrap());
}

fn test_source(options: &VerifyCommand, source: &str) -> (TestServer, FileId) {
    let server = TestServer::new(options);
    let file = server
        .files
        .lock()
        .unwrap()
        .add(SourceFilePath::Builtin, source.to_owned())
        .id;
    (server, file)
}

#[test]
fn omega_explains_entry_and_body() {
    let source = "@wlp proc main() -> (x: UInt) {
        @omega_invariant(n, [x <= n])
        while x > 0 { x = x - 1 }
    }";
    let options = VerifyCommand::default();
    let (mut server, file) = test_source(&options, source);
    let (module, tcx) = parse_and_tycheck(
        &options.input_options,
        &options.debug_options,
        &mut server,
        &[file],
    )
    .unwrap();
    let SourceUnit::Decl(decl) = &*module.items[0] else {
        unreachable!()
    };
    let explanation = explain_decl_vc(&tcx, decl, &LimitsRef::new(None, None))
        .unwrap()
        .unwrap();
    let files = server.files.lock().unwrap();
    let steps: Vec<_> = explanation.into_iter().map(|e| e.render(&files)).collect();
    let hovers: Vec<_> = steps.iter().flat_map(|e| e.hover_steps()).collect();
    assert!(hovers.contains(&"inf n: UInt. [x <= n]"));
    assert!(hovers.contains(&"ite(n == 0, 1, [x - 1 <= n - 1])"));
}

#[test]
fn core_explanations_preserve_failed_side_conditions() {
    let source = "@wp proc p() -> () pre 1 post 1 {
        @ast(true, 1, v, 1, 1)
        while true {}
    }";
    let mut options = VerifyCommand::default();
    options.lsp_options.explain_core_vc = true;
    let (mut server, file) = test_source(&options, source);
    let verified =
        verify_files_sync(&options, LimitsRef::new(None, None), &mut server, &[file]).unwrap();
    assert!(!verified);
    assert!(server.diagnostics.iter().any(|d| {
        d.to_string()
            .contains("Verification incomplete. Unproved side condition: p_progress_condition")
    }));
}
