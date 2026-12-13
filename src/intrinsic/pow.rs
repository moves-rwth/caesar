//! Exponentiation with nonnegative exponents.

use std::rc::Rc;

use z3::{
    AstKind,
    ast::{Ast, Int, Real},
};
use z3rro::{UInt, UReal};

use crate::{
    ast::{DeclKind, Expr, Ident, Span, Symbol, TyKind},
    front::tycheck::{Tycheck, TycheckError},
    smt::{SmtCtx, symbolic::Symbolic},
    tyctx::TyCtx,
};

use super::FuncIntrin;

pub fn init_pow(tcx: &mut TyCtx) {
    let name = Ident::with_dummy_span(Symbol::intern("pow"));
    tcx.declare_global(DeclKind::FuncIntrin(Rc::new(PowIntrin(name))));
}

#[derive(Debug)]
struct PowIntrin(Ident);

impl FuncIntrin for PowIntrin {
    fn name(&self) -> Ident {
        self.0
    }

    fn tycheck(
        &self,
        tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<TyKind, TycheckError> {
        let [base, exponent] = args else {
            return Err(TycheckError::ArgumentCountMismatch {
                span: call_span,
                callee: 2,
                caller: args.len(),
            });
        };
        match (base.ty.as_ref().unwrap(), exponent.ty.as_ref().unwrap()) {
            (ty @ (TyKind::UInt | TyKind::Int | TyKind::UReal | TyKind::Real), TyKind::UInt) => {
                Ok(ty.clone())
            }
            (TyKind::UInt | TyKind::UReal, TyKind::UReal) => {
                tycheck.try_cast(base.span, &TyKind::UReal, base)?;
                Ok(TyKind::UReal)
            }
            (TyKind::Int | TyKind::Real, _) => Err(TycheckError::InvalidArgument {
                span: exponent.span,
                message: "pow requires a UInt exponent for an Int or Real base",
            }),
            (TyKind::UInt | TyKind::UReal, _) => Err(TycheckError::InvalidArgument {
                span: exponent.span,
                message: "pow requires a UInt or UReal exponent",
            }),
            _ => Err(TycheckError::InvalidArgument {
                span: base.span,
                message: "pow requires a UInt, Int, UReal or Real base",
            }),
        }
    }

    fn translate_call<'ctx>(
        &self,
        _ctx: &SmtCtx<'ctx>,
        _return_ty: &TyKind,
        args: &[Symbolic<'ctx>],
    ) -> Symbolic<'ctx> {
        match args {
            [Symbolic::UInt(b), Symbolic::UInt(n)] => Symbolic::UInt(b.power(n)),
            [Symbolic::Int(b), Symbolic::UInt(n)] => Symbolic::Int(b.power(n.as_int())),
            [Symbolic::UReal(b), Symbolic::UInt(n)] => {
                Symbolic::UReal(UReal::unchecked_from_real(pow_uint(b.as_real(), n)))
            }
            [Symbolic::Real(b), Symbolic::UInt(n)] => Symbolic::Real(pow_uint(b, n)),
            [Symbolic::UReal(b), Symbolic::UReal(x)] => Symbolic::UReal(b.power(x)),
            _ => unreachable!("invalid arguments to pow"),
        }
    }
}

fn pow_uint<'ctx>(base: &Real<'ctx>, n: &UInt<'ctx>) -> Real<'ctx> {
    // simplify so that 3 / 4 and 0.75 use the same encoding.
    let value = base.simplify();
    if value.kind() == AstKind::Numeral
        && let Some((a, b)) = value.as_real()
        && b > 1
    {
        // (a/b)^n = a^n / b^n, where b^n is positive and the division is real.
        let power = |x| Real::from_int(&Int::from_i64(base.get_ctx(), x).power(n.as_int()));
        return power(a) / power(b);
    }
    base.power(&Real::from_int(n.as_int()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::driver::commands::verify::{single_desugar_test, verify_test};

    #[test]
    fn rational_powers_use_integer_powers_and_real_division() {
        let ctx = z3::Context::new(&z3::Config::new());
        let n = UInt::unchecked_from_int(Int::new_const(&ctx, "n"));
        let int = |x| Int::from_i64(&ctx, x);
        let real = |x| Real::from_int(&int(x));
        let expected =
            Real::from_int(&int(-3).power(n.as_int())) / Real::from_int(&int(4).power(n.as_int()));
        assert_eq!(pow_uint(&(real(-6) / real(8)), &n), expected);

        let x = Real::new_const(&ctx, "x");
        assert_eq!(pow_uint(&x, &n), x.power(&Real::from_int(n.as_int())));
    }

    #[test]
    fn invalid_arguments() {
        for (args, expected) in [
            ("2", "Expected 2 arguments, got 1"),
            ("2, i", "UInt or UReal exponent"),
            ("2, r", "UInt or UReal exponent"),
            ("i, 0.5", "UInt exponent"),
            ("r, 0.5", "UInt exponent"),
            ("∞, 2", "UInt, Int, UReal or Real base"),
            ("2, ∞", "UInt or UReal exponent"),
        ] {
            let source = format!("proc p(i: Int, r: Real) -> () {{ assert pow({args}) }}");
            let error = single_desugar_test(&source).unwrap_err();
            assert!(error.to_string().contains(expected), "{source}: {error}");
        }
    }

    #[test]
    fn user_defined_pow_takes_precedence() {
        let source = r#"
            domain D { func pow(x: UInt, n: UInt): UInt = x + n }
            proc p() -> () { assert ?(pow(2, 3) == 5) }
        "#;
        assert!(verify_test(source).0.unwrap());
    }
}
