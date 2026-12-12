//! Encodings of (possibly recursive) funcs into SMT. We implement all kinds of
//! function encodings based on the literature, with various stages of
//! restrictions on instantiations of defining axioms. The benefit of those is
//! that we make verification (or even counter-examples) more stable and
//! sometimes also much faster.

pub mod axiomatic;
mod recfun;
mod util;
pub use recfun::RecFunFunctionEncoder;
use z3rro::{SmtInvariant, quantifiers::Weight, scope::SmtScope};
pub mod fuel;

use crate::{
    ast::{DeclRef, FuncDecl, Ident},
    smt::{
        SmtCtx,
        symbolic::{ScopeSymbolic, Symbolic},
        translate_exprs::{TranslationError, VariableBindings},
        ty_to_sort,
    },
};
use z3::{
    Sort,
    ast::{Bool, Dynamic},
};

/// Higher weight that is used to deprioritize the computation axiom (c.f.
/// [`Weight::DEFAULT`]).
const WEIGHT_COMPUTATION: Weight = Weight(3);

type FunctionSignature<'ctx> = (Ident, Vec<Sort<'ctx>>, Sort<'ctx>);

/// Allocate one SMT constant of the declared argument sort for each function parameter.
pub fn parameter_bindings<'ctx>(ctx: &SmtCtx<'ctx>, func: &FuncDecl) -> VariableBindings<'ctx> {
    let mut parameters = VariableBindings::default();
    for param in &func.inputs.node {
        let sort = ty_to_sort(ctx, &param.ty);
        let arg = Dynamic::fresh_const(ctx.ctx(), &param.name.name.to_owned(), &sort);
        let symbolic = Symbolic::from_dynamic(ctx, &param.ty, &arg);
        let mut scope = SmtScope::new();
        scope.add_bound(&arg);
        if let Some(invariant) = symbolic.smt_invariant() {
            scope.add_constraint(&invariant);
        }
        parameters.bind(param.name, ScopeSymbolic { symbolic, scope });
    }
    parameters
}

/// A specific strategy for encoding custom interpreted functions
pub trait FunctionEncoder<'ctx>: 'ctx {
    /// Convert this encoder into a boxed trait object. We use it to make
    /// dynamic dispatch easier to access.
    fn into_boxed(self) -> Box<dyn FunctionEncoder<'ctx>>;

    /// Translate the function declaration. The result may be a list of
    /// signatures (e.g. if the function is translated to multiple variants, as
    /// is the case for [`fuel::fuel_mono`])).
    fn translate_signature(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
    ) -> Vec<FunctionSignature<'ctx>>;

    /// Encode the function and its return-type invariant using the supplied parameter bindings.
    /// The returned axioms include the definitions of fresh symbols introduced by the body.
    /// A free name without a parameter binding is reported as [`TranslationError::UnboundVariable`].
    fn translate_axioms(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
        parameters: VariableBindings<'ctx>,
    ) -> Result<Vec<Bool<'ctx>>, TranslationError>;

    /// Call the function with the given arguments.
    fn translate_call(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
        args: Vec<Symbolic<'ctx>>,
    ) -> Symbolic<'ctx>;

    /// Whether this function encoder would make use of lit wrapping for this
    /// function. This is only true for the fuel encodings and for funcs that
    /// have bodies.
    fn func_uses_lit_wrap(&self, func: &DeclRef<FuncDecl>) -> bool;
}
