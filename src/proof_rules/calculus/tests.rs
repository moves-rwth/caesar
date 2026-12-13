use crate::driver::commands::verify::verify_test;
use crate::servers::TestServer;

fn diagnostics_text(server: &mut TestServer) -> String {
    let diagnostics = std::mem::take(&mut server.diagnostics);
    let files = server.files.lock().unwrap();
    diagnostics
        .into_iter()
        .map(|diag| diag.into_string(&files))
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn test_optional_terminator_inference_soundness() {
    // each VC is valid, but the approximation determines whether it proves the claim
    for (calculus, direction, terminator, bound, expect_unsound) in [
        ("@wp", "coproc", None, "0", true),
        ("@wlp", "proc", None, "1", true),
        ("", "proc", None, "0", false),
        ("", "coproc", None, "∞", false),
        ("", "coproc", Some("0"), "0", true),
        ("", "proc", Some("1"), "1", true),
        ("", "proc", Some("∞"), "∞", true),
    ] {
        let suffix = terminator.map_or(String::new(), |expr| format!(", {expr}"));
        for rule in [
            format!("@unroll(1{suffix})"),
            format!("@omega_invariant(n, {bound}{suffix})"),
        ] {
            let source = format!(
                "{calculus} {direction} main() -> () pre {bound} post 0 {{ {rule} while true {{}} }}"
            );
            let (result, mut server) = verify_test(&source);
            assert_eq!(result.unwrap(), !expect_unsound, "{source}");
            let diagnostics = diagnostics_text(&mut server);
            assert_eq!(
                diagnostics.contains("Unsound verification"),
                expect_unsound,
                "{source}\n{diagnostics}"
            );
        }
    }
}

#[test]
fn test_induction_refutations_follow_the_calculus() {
    // the loop exits immediately, so a failed inductivity check must not refute pre = post
    for (proc, f, rule, approximation) in [
        ("@wp proc", 1, "@invariant(0)", "over-approximated"),
        ("@wlp coproc", 0, "@k_induction(2, 1)", "under-approximated"),
    ] {
        let source = format!("{proc} p() -> () pre {f} post {f} {{ {rule} while false {{}} }}");
        let (result, mut server) = verify_test(&source);
        let diagnostics = diagnostics_text(&mut server);
        assert!(!result.unwrap(), "{source}\n{diagnostics}");
        assert!(diagnostics.contains("Unsound verification"));
        assert!(diagnostics.contains(approximation));
    }
}

#[test]
fn test_ast_is_only_sound_for_lower_bounds() {
    for (direction, expect_unsound) in [("proc", false), ("coproc", true)] {
        let source = format!(
            "@wp {direction} main() -> () pre 1 post 1 {{ @ast(true, 0, v, 1, 1) while false {{}} }}"
        );
        let (result, mut server) = verify_test(&source);
        assert_eq!(result.unwrap(), !expect_unsound, "{source}");
        let diagnostics = diagnostics_text(&mut server);
        assert_eq!(
            diagnostics.contains("Unsound verification"),
            expect_unsound,
            "{source}\n{diagnostics}"
        );
        if expect_unsound {
            assert!(diagnostics.contains("under-approximated"), "{diagnostics}");
        }
    }
}

#[test]
fn test_failed_progress_blocks_proofs_and_refutations() {
    for (proc, pre) in [("proc", 1), ("coproc", 0)] {
        let source = format!(
            "@wp {proc} p() -> () pre {pre} post 1 {{ @ast(true, 1, v, 1, 1) while true {{}} }}"
        );
        let (result, mut server) = verify_test(&source);
        assert!(!result.unwrap());
        let diagnostics = diagnostics_text(&mut server);
        assert!(diagnostics.contains("Counter-example to side condition"));
        assert!(!diagnostics.contains("Counter-example to property"));
        assert!(!diagnostics.contains("Unsound verification"));
        assert_eq!(
            diagnostics
                .contains("Verification incomplete. Unproved side condition: p_progress_condition"),
            proc == "proc",
            "{diagnostics}"
        );
    }

    let (_, mut server) =
        verify_test("@wp coproc p() -> () pre 0 post 1 { @ast(true, 0, v, 1, 1) while false {} }");
    assert!(diagnostics_text(&mut server).contains("Counter-example to property"));
}

#[test]
fn test_nested_ast_is_not_an_exact_loop_body() {
    let source = r#"
        @wp proc main() -> ()
            pre 1
            post 1
        {
            @ast(true, 0, v, 1, 1)
            while false {
                @ast(true, 0, w, 1, 1)
                while false {}
            }
        }
    "#;
    let (result, mut server) = verify_test(source);
    assert!(!result.unwrap());
    let diagnostics = diagnostics_text(&mut server);
    assert!(
        diagnostics.contains("Unsound verification"),
        "{diagnostics}"
    );
    assert!(
        diagnostics.contains("unknown approximation"),
        "{diagnostics}"
    );
}

#[test]
fn test_unsound_refutation() {
    let source = r#"
    @wp
    proc main() -> ()
        pre 1
        post 0
    {
        @unroll(1, 0)
        while true {}
    }
    "#;

    let (res, mut server) = verify_test(source);
    assert!(!res.unwrap());

    let diagnostics = diagnostics_text(&mut server);
    assert!(diagnostics.contains("Counter-example to verification found"));
    assert!(diagnostics.contains("pre-quantity evaluated to"));
}

#[test]
fn test_modular_call_refutes_only_verification() {
    for (direction, body) in [
        ("proc", "ok = half()"),
        ("coproc", "var result: Bool = half()\n ok = result"),
    ] {
        let source = format!(
            r#"
            @wp {direction} half() -> (ok: Bool)
                pre 0.2 post 0.4 * [ok]
            {{ ok = flip(0.5) }}

            @wp {direction} caller() -> (ok: Bool)
                pre 0.4 post 0.8 * [ok]
            {{ {body} }}
            "#
        );
        let (result, mut server) = verify_test(&source);
        assert!(!result.unwrap());
        let diagnostics = diagnostics_text(&mut server);
        assert!(
            diagnostics.contains("Counter-example to verification found"),
            "{diagnostics}"
        );
    }
}

#[test]
fn test_k_induction_failed_proofs() {
    for proc in ["@wp coproc", "@wlp proc"] {
        let source = format!(
            "{proc} p() -> () {{ var x: UInt @k_induction(1, x) while 1 <= x {{ x = x - 1 }} }}"
        );
        let (result, mut server) = verify_test(&source);
        assert!(!result.unwrap());
        assert!(diagnostics_text(&mut server).contains("Counter-example to verification found"));
    }
}

#[test]
fn test_procedure_calculus_resolution() {
    let source = "@wp proc p(wp: UInt) -> () pre 1 post 1 { @invariant(1) while true {} }";
    let (result, mut server) = verify_test(source);
    assert!(!result.unwrap());
    assert!(diagnostics_text(&mut server).contains("Unsound verification"));
    assert!(verify_test("@invariant proc p() -> () {}").0.is_err());
}

#[test]
fn test_wrong_annotation_usage() {
    // this should produce an error
    let source = r#"
        proc main() -> () {
            @invariant(1) // must be on a loop
            var x: UInt
        }
    "#;
    let res = verify_test(source).0; // should fail
    assert!(res.is_err());
    let err = res.unwrap_err();
    assert!(
        err.to_string()
            .contains("The proof rule `invariant` must be used on a while loop.")
    );
}

#[test]
fn test_calculus_mismatch() {
    // this should produce an error
    let source = r#"
        @wp
        proc wp_proc() -> () {}
        @wlp
        proc wlp_proc() -> () {
            wp_proc() // this should not be called inside a @wlp annotated procedure
        }
    "#;

    let res = verify_test(source).0;
    assert!(res.is_err());
    let err = res.unwrap_err();
    assert!(
        err.to_string()
            .contains("Cannot call `wp` proc from `wlp` proc.")
    );
}

#[test]
fn test_correct_calculus_call() {
    let source = r#"
        @wp
        proc wp_proc() -> () {}
        @wp
        proc main() -> () {
            wp_proc() // this should be allowed
        }
    "#;
    let res = verify_test(source).0;
    assert!(res.is_ok());
}

#[test]
fn test_missing_calculus_call() {
    let source = r#"

            proc default_proc() -> () {}

            @wp
            proc wp_proc() -> () {
                default_proc() // this should be allowed
            }
        "#;
    let res = verify_test(source).0;
    assert!(res.is_ok());
}

#[test]
fn test_recursion_with_wp_proc() {
    let source = r#"
    @wp
    proc A() -> () {
        var x: UInt
        A()
    }

    "#;
    let res = verify_test(source).0;
    assert!(res.is_err());
    let err = res.unwrap_err();
    assert!(
        err.to_string().contains(
            "Potentially recursive calls are not allowed in a proc with the `wp` calculus."
        )
    );
}

#[test]
fn test_indirect_recursion_with_wlp_coproc() {
    let source = r#"
    @wlp
    coproc A() -> () {
        var x: UInt
        B()
    }

    coproc B() -> () {
        var x: UInt
        A()
    }

    "#;
    let res = verify_test(source).0;
    assert!(res.is_err());
    let err = res.unwrap_err();
    assert!(err.to_string().contains(
        "Potentially recursive calls are not allowed in a coproc with the `wlp` calculus."
    ));
}

#[test]
fn test_call_to_recursion() {
    let source = r#"
    @wp
    proc A() -> () {
        var x: UInt
        B() // this should be allowed
    }

    proc B() -> () {
        var y: UInt
        C()
    }

    proc C() -> () {
        var z: UInt
        B()
    }
    "#;
    let res = verify_test(source).0;
    assert!(res.is_ok());
}

#[test]
fn test_recursion_without_calculus() {
    let source = r#"
    proc A() -> () {
        var x: UInt
        A() // this should be allowed
    }

    "#;
    let res = verify_test(source).0;

    assert!(res.is_ok());
}

#[test]
fn test_recursion_with_wlp_proc() {
    let source = r#"
    @wlp
    proc A() -> () {
        var x: UInt
        B() // this should be allowed
    }

    proc B() -> () {
        var y: UInt
        A()
    }

    "#;
    let res = verify_test(source).0;

    assert!(res.is_ok());
}

#[test]
fn test_recursion_with_wlp_coproc() {
    let source = r#"
    @wlp
    coproc A() -> () {
        var x: UInt
        A()
    }

    "#;
    let res = verify_test(source).0;
    assert!(res.is_err());
    let err = res.unwrap_err();
    assert!(err.to_string().contains(
        "Potentially recursive calls are not allowed in a coproc with the `wlp` calculus."
    ));
}
