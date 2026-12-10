mod fuel_mono;
mod fuel_param;
pub mod literals;

use std::collections::HashSet;

pub use fuel_mono::FuelMonoFunctionEncoder;
pub use fuel_param::FuelParamFunctionEncoder;

use itertools::Itertools;
use z3::ast::Bool;
use z3rro::quantifiers::QuantifierMeta;

use crate::{
    ast::{FuncDecl, Ident},
    smt::{
        SmtCtx,
        funcs::{
            WEIGHT_COMPUTATION,
            axiomatic::{AxiomInstantiation, PartialEncoding},
            fuel::literals::LiteralExprCollector,
            util::{mk_call_expr, translate_equational_axiom, translate_return_invariant},
        },
        translate_exprs::{
            TranslationError, VariableBindings, translate_in, translate_in_with_literals,
        },
    },
};

#[derive(Debug)]
pub struct FuelEncodingOptions {
    /// How to encode partial function's definitions.
    pub partial_encoding: PartialEncoding,
    /// The maximum fuel value to use in the encoding.
    pub max_fuel: usize,
    /// Whether to add computation axioms.
    pub computation: bool,
    /// Whether to add synonym axioms.
    /// If `false`, the synonym axiom is not added, which may lead to spurious
    /// counter-examples.
    pub synonym_axiom: bool,
    /// Fuel functions to encode. All other encountered functions will be
    /// encoded using the default (axiomatic) encoding.
    pub fuel_functions: HashSet<Ident>,
}

trait FuelType: Clone + Sized {
    fn succ(&self) -> Self;
}

/// Defines a trait for encoders that handle fuel in function applications.
trait FuelEncoder<'ctx>: Sized {
    type Fuel: FuelType;

    /// Set the fuel for function calls in the next expression and return its previous value.
    /// Each call to [`translate_in`] starts a fresh cache, so translating the same expression at a different fuel selects the corresponding function application.
    fn set_fuel(&self, ctx: &SmtCtx<'ctx>, fuel: Self::Fuel) -> Self::Fuel;

    /// Check that function applications use the encoder whose fuel we are changing.
    /// Panics if this is not the case.
    fn assert_current_encoder(encoder: &Self, ctx: &SmtCtx<'ctx>) {
        assert!(std::ptr::addr_eq(ctx.function_encoder(), encoder));
    }
}

/// Return the defining equation at `succ(fuel)` and the axioms defining any extrema in its body.
///
/// Intuitively, the generated axiom looks like this:
/// ```text
/// forall fuel, <args...> @trigger(func_name(succ(fuel), <args...>)) . func_name(succ(fuel), <args...>) = <body>
/// ```
/// where `<body>` is the body of the function with `fuel` as the fuel value.
///
/// The [`FuelEncoder`] selects either a monomorphic function variant or an explicit fuel argument for each call.
fn fuel_definitional_axiom<'ctx, E: FuelEncoder<'ctx>>(
    encoder: &E,
    partial_encoding: PartialEncoding,
    fuel: &E::Fuel,
    ctx: &SmtCtx<'ctx>,
    func: &FuncDecl,
    parameters: &VariableBindings<'ctx>,
) -> Result<Vec<Bool<'ctx>>, TranslationError> {
    assert!(std::ptr::addr_eq(ctx.function_encoder(), encoder));

    // the encoded application with the incremented fuel
    let app = mk_call_expr(ctx.tcx, func);
    let original_fuel = encoder.set_fuel(ctx, fuel.succ());
    let symbolic_app = translate_in(ctx, parameters, |t| t.translate_symbolic(&app));

    // the translated body with fuel
    encoder.set_fuel(ctx, fuel.clone());
    let body_ref = func.body.borrow();
    let body = body_ref.as_ref().unwrap();
    let symbolic_body = translate_in(ctx, parameters, |t| t.translate_symbolic(body));

    encoder.set_fuel(ctx, original_fuel);
    Ok(translate_equational_axiom(
        ctx,
        AxiomInstantiation::Decreasing,
        parameters.smt_scope(ctx),
        partial_encoding,
        symbolic_app?,
        symbolic_body?,
        QuantifierMeta::new(format!("{}(definitional)", func.name)),
    ))
}

/// Build the return invariant at this fuel value if the result type has one.
/// A missing function parameter is a translation error.
///
/// Intuitively, the generated axiom looks like this:
/// ```text
/// forall fuel, <args...> @trigger(func_name(fuel, <args...>)) . smt_invariant(func_name(fuel, <args...>))
/// ```
/// where `smt_invariant` is based on the [`SmtInvariant`] trait of the return
/// value's type of the function.
fn fuel_return_invariant<'ctx, E: FuelEncoder<'ctx>>(
    encoder: &E,
    fuel: &E::Fuel,
    ctx: &SmtCtx<'ctx>,
    func: &FuncDecl,
    parameters: &VariableBindings<'ctx>,
) -> Result<Option<Bool<'ctx>>, TranslationError> {
    assert!(std::ptr::addr_eq(ctx.function_encoder(), encoder));

    let original_fuel = encoder.set_fuel(ctx, fuel.clone());
    let axiom = translate_return_invariant(
        AxiomInstantiation::Decreasing,
        parameters,
        ctx,
        func,
        &format!("{}(return_invariant)", func.name),
    );
    encoder.set_fuel(ctx, original_fuel);

    axiom
}

/// Build the fuel synonym axiom for a function with `succ(fuel)`, saying that
/// the following holds:
/// ```text
/// f(succ(fuel), args...) = f(fuel, args...)
/// ```
fn fuel_synonym_axiom<'ctx, E: FuelEncoder<'ctx>>(
    encoder: &E,
    fuel: &E::Fuel,
    ctx: &SmtCtx<'ctx>,
    func: &FuncDecl,
    parameters: &VariableBindings<'ctx>,
) -> Result<Vec<Bool<'ctx>>, TranslationError> {
    assert!(std::ptr::addr_eq(ctx.function_encoder(), encoder));

    let app = mk_call_expr(ctx.tcx, func);

    // the encoded application in head context
    let original_fuel = encoder.set_fuel(ctx, fuel.succ());
    let symbolic_app = translate_in(ctx, parameters, |t| t.translate_symbolic(&app));

    // the encoded application in body context
    encoder.set_fuel(ctx, fuel.clone());
    let symbolic_body = translate_in(ctx, parameters, |t| t.translate_symbolic(&app));

    encoder.set_fuel(ctx, original_fuel);
    Ok(translate_equational_axiom(
        ctx,
        AxiomInstantiation::Decreasing,
        parameters.smt_scope(ctx),
        PartialEncoding::Partial,
        symbolic_app?,
        symbolic_body?,
        QuantifierMeta::new(format!("{}(fuel_synonym)", func.name)),
    ))
}

/// Build the computation axiom for a function with `fuel`, allowing unbounded
/// computation for "literal" expressions. This is similar to the definitional
/// axiom, but the func's input parameters are wrapped in a literal marker
/// (using ``)
///
/// Intuitively, the generated axiom looks like this:
/// ```text
/// forall fuel, <args...> @trigger(func_name(fuel, Lit(<args...>))) . func_name(fuel, Lit(<args...>)) = <body>
/// ```
/// where `<body>` is the body of the function with `fuel` as the fuel value.
fn fuel_computation_axiom<'ctx, E: FuelEncoder<'ctx>>(
    encoder: &E,
    fuel: &E::Fuel,
    ctx: &SmtCtx<'ctx>,
    func: &FuncDecl,
    parameters: &VariableBindings<'ctx>,
) -> Result<Vec<Bool<'ctx>>, TranslationError> {
    assert!(std::ptr::addr_eq(ctx.function_encoder(), encoder));

    let app = mk_call_expr(ctx.tcx, func);

    let original_fuel = encoder.set_fuel(ctx, fuel.clone());

    let param_vars = func
        .inputs
        .node
        .iter()
        .map(|param| param.name)
        .collect_vec();

    let mut literal_exprs = LiteralExprCollector::new(ctx)
        .add_literal_vars(param_vars)
        .collect_literals(func.body.borrow_mut().as_mut().unwrap());

    // the result of the computation axiom should itself never be considered literal in practice.
    // otherwise, some computation examples hang.
    // the paper uses if-then-else to stop propagation of literal information.
    // this has essentially the same effect in practice, but never making the result literal
    // is the more distilled version.
    literal_exprs.remove(func.body.borrow_mut().as_mut().unwrap());

    // add arguments to ensure that they are lit-wrapped in the trigger
    literal_exprs.extend(app.children().into_iter().cloned());

    let body_ref = func.body.borrow();
    let body = body_ref.as_ref().unwrap();

    let app_z3 = translate_in_with_literals(ctx, parameters, &literal_exprs, |t| {
        t.translate_symbolic(&app)
    });
    let body_z3 = translate_in_with_literals(ctx, parameters, &literal_exprs, |t| {
        t.translate_symbolic(body)
    });

    encoder.set_fuel(ctx, original_fuel);
    Ok(translate_equational_axiom(
        ctx,
        AxiomInstantiation::Decreasing,
        parameters.smt_scope(ctx),
        PartialEncoding::Partial,
        app_z3?,
        body_z3?,
        QuantifierMeta {
            weight: WEIGHT_COMPUTATION,
            ..QuantifierMeta::new(format!("{}(computation)", func.name))
        },
    ))
}
