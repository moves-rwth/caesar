//! Intrinsics for list operations.

use std::rc::Rc;

use crate::{
    ast::{DeclKind, Expr, Files, Ident, Span, Symbol, TyKind},
    front::tycheck::{ExpectedKind, Tycheck, TycheckError},
    smt::{SmtCtx, symbolic::Symbolic},
    tyctx::TyCtx,
};

use super::FuncIntrin;

pub fn init_lists(_files: &mut Files, tcx: &mut TyCtx) {
    let select = SelectIntrin(Ident::with_dummy_span(Symbol::intern("select")));
    tcx.declare_global(DeclKind::FuncIntrin(Rc::new(select)));
    let store = StoreIntrin(Ident::with_dummy_span(Symbol::intern("store")));
    tcx.declare_global(DeclKind::FuncIntrin(Rc::new(store)));
    let len = LenIntrin(Ident::with_dummy_span(Symbol::intern("len")));
    tcx.declare_global(DeclKind::FuncIntrin(Rc::new(len)));
}

/// The function that retrieves an element from the list at some index.
///
/// It takes two arguments: The list `list` and the index `index` of type [`z3rro::UInt`].
#[derive(Debug)]
pub struct SelectIntrin(Ident);

impl FuncIntrin for SelectIntrin {
    fn name(&self) -> Ident {
        self.0
    }

    fn tycheck(
        &self,
        tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<TyKind, TycheckError> {
        let (list, index) = if let [list, index] = args {
            (list, index)
        } else {
            return Err(TycheckError::ArgumentCountMismatch {
                span: call_span,
                callee: args.len(),
                caller: 2,
            });
        };
        let element_ty = if let TyKind::List(element_ty) = list.ty.as_ref().unwrap() {
            element_ty
        } else {
            return Err(TycheckError::ExpectedKind {
                span: call_span,
                expr: list.clone(),
                kind: ExpectedKind::List,
            });
        };
        tycheck.try_cast(call_span, &TyKind::UInt, index)?;
        Ok(*element_ty.clone())
    }

    fn translate_call<'ctx>(
        &self,
        ctx: &SmtCtx<'ctx>,
        return_ty: &TyKind,
        args: &[Symbolic<'ctx>],
    ) -> Symbolic<'ctx> {
        let [Symbolic::List(list), Symbolic::UInt(index)] = args else {
            unreachable!()
        };
        Symbolic::from_dynamic(ctx, return_ty, &list.get(index))
    }
}

/// The function that stores an element into the list at some index.
///
/// It takes three arguments: The list `list` and the index `index` of type
/// [`z3rro::UInt`], and the value.
#[derive(Debug)]
pub struct StoreIntrin(Ident);

impl FuncIntrin for StoreIntrin {
    fn name(&self) -> Ident {
        self.0
    }

    fn tycheck(
        &self,
        tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<TyKind, TycheckError> {
        let (list, index, value) = if let [list, index, value] = args {
            (list, index, value)
        } else {
            return Err(TycheckError::ArgumentCountMismatch {
                span: call_span,
                callee: args.len(),
                caller: 3,
            });
        };
        let list_ty = list.ty.as_ref().unwrap();
        let element_ty = if let TyKind::List(element_ty) = list_ty {
            element_ty
        } else {
            return Err(TycheckError::ExpectedKind {
                span: call_span,
                expr: list.clone(),
                kind: ExpectedKind::List,
            });
        };
        tycheck.try_cast(call_span, &TyKind::UInt, index)?;
        tycheck.try_cast(call_span, element_ty, value)?;
        Ok(list_ty.clone())
    }

    fn translate_call<'ctx>(
        &self,
        ctx: &SmtCtx<'ctx>,
        _return_ty: &TyKind,
        args: &[Symbolic<'ctx>],
    ) -> Symbolic<'ctx> {
        let [Symbolic::List(list), Symbolic::UInt(index), value] = args else {
            unreachable!()
        };
        Symbolic::List(list.set(index, &value.clone().into_dynamic(ctx)))
    }
}

/// Retrieve the length of a list.
#[derive(Debug)]
pub struct LenIntrin(Ident);

impl FuncIntrin for LenIntrin {
    fn name(&self) -> Ident {
        self.0
    }

    fn tycheck(
        &self,
        _tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<TyKind, TycheckError> {
        if args.len() != 1 {
            return Err(TycheckError::ArgumentCountMismatch {
                span: call_span,
                callee: args.len(),
                caller: 1,
            });
        }
        Ok(TyKind::UInt)
    }

    fn translate_call<'ctx>(
        &self,
        _ctx: &SmtCtx<'ctx>,
        _return_ty: &TyKind,
        args: &[Symbolic<'ctx>],
    ) -> Symbolic<'ctx> {
        let [Symbolic::List(list)] = args else {
            unreachable!()
        };
        Symbolic::UInt(list.len())
    }
}

#[cfg(test)]
mod test {
    use crate::driver::commands::verify::verify_test;

    #[test]
    fn test_store() {
        let code = r#"
            proc proc_store(list: []UInt, index: UInt, value: UInt) -> (res: []UInt)
                pre ?(index < len(list))
                post ?(forall i: UInt. (i < len(list) && i != index) ==> (select(res, i) == select(list, i)))
                post ?(select(res, index) == value)
            {
                res = store(list, index, value)
            }
        "#;
        assert!(verify_test(code).0.unwrap());
    }
}
