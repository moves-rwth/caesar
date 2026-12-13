//! Prove equality with the expected VC by checking both bounds for arbitrary f.

use crate::driver::commands::verify::verify_test;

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
fn substitutions_and_signed_subtraction() {
    let source = "proc check(x: UInt, y: UInt) -> () pre 1 post [
        let(x, 2, x + 1) == (x + 1)[x -> 2] &&
        (x < y)[x -> y, y -> x] == (y < x) &&
        (x < y)[x -> y][y -> x] == (x < x) &&
        cast(Int, 0) - 1 < 0 && cast(Int, 0 - 1) == 0
    ] {}";
    assert!(verify_test(source).0.unwrap());
}
