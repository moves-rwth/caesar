use itertools::Itertools;
use z3::{
    DeclKind, Pattern, Sort,
    ast::{Ast, Bool, Dynamic},
};
use z3rro::{
    SmtEq, SmtInvariant,
    quantifiers::{QuantifierMeta, Weight},
    scope::SmtScope,
};

use crate::{
    ast::{Expr, ExprBuilder, FuncDecl, Ident, SpanVariant, TyKind},
    smt::{
        SmtCtx,
        funcs::axiomatic::AxiomInstantiation,
        symbolic::Symbolic,
        translate_exprs::{TranslatedExpr, TranslationError, VariableBindings},
        ty_to_sort,
    },
    tyctx::TyCtx,
};

/// Generate the pattern list for the axiom direction. If the direction is
/// decreasing, it returns a single pattern with the head of the axiom
/// as the only element. If the direction is bidirectional, it returns an
/// empty pattern list.
fn generate_patterns<'ctx>(
    name: &str,
    instantiation: AxiomInstantiation,
    head: &Dynamic<'ctx>,
) -> Vec<Pattern<'ctx>> {
    if contains_ite(head) {
        tracing::warn!(
            "Axiom {} pattern contains an `ite` expression, which is not supported. Will not emit pattern {}.",
            name,
            head
        );
        return vec![];
    }

    match instantiation {
        AxiomInstantiation::Decreasing => vec![Pattern::new(head.get_ctx(), &[head])],
        AxiomInstantiation::Bidirectional => vec![],
    }
}

fn contains_ite(ast: &Dynamic<'_>) -> bool {
    match ast.kind() {
        z3::AstKind::Numeral | z3::AstKind::Var => false,
        z3::AstKind::App => {
            let decl = ast.decl();
            if decl.kind() == DeclKind::ITE {
                true
            } else {
                ast.children().iter().any(contains_ite)
            }
        }
        _ => unreachable!(),
    }
}

/// Return the definitions needed by both terms and the equation `forall inputs. head = body`.
pub fn translate_equational_axiom<'ctx>(
    ctx: &SmtCtx<'ctx>,
    instantiation: AxiomInstantiation,
    scope: &SmtScope<'ctx>,
    head: TranslatedExpr<'ctx, Symbolic<'ctx>>,
    body: TranslatedExpr<'ctx, Symbolic<'ctx>>,
    name: &str,
    weight: Weight,
) -> Vec<Bool<'ctx>> {
    let head_term = head.term.into_dynamic(ctx);
    let body_term = body.term.into_dynamic(ctx);

    let mut meta = QuantifierMeta::new(name);
    meta.weight = weight;
    meta.set_patterns(generate_patterns(name, instantiation, &head_term));
    let equation = scope.forall(&meta, &head_term.smt_eq(&body_term));

    // each definition already quantifies its own variables.
    // the solver needs both sets of definitions alongside the quantified equation.
    let mut axioms = head.definitions;
    axioms.extend(body.definitions);
    axioms.push(equation);
    axioms
}

/// Return the SMT value bound to each of `func`'s formal parameters, in the order they appear in its signature.
/// For `f(x, y) = x` with bindings `x ↦ a` and `y ↦ b`, this returns `[a, b]` for the application `f(a, b)`.
pub fn parameter_values<'ctx>(
    ctx: &SmtCtx<'ctx>,
    func: &FuncDecl,
    parameters: &VariableBindings<'ctx>,
) -> Result<Vec<Symbolic<'ctx>>, TranslationError> {
    func.inputs
        .node
        .iter()
        .map(|param| {
            parameters
                .lookup(ctx, param.name)
                .cloned()
                .ok_or(TranslationError::UnboundVariable(param.name))
        })
        .collect()
}

/// Quantify the result type's invariant over the parameters, using the function application as the pattern.
/// Returns `Ok(None)` for a result type without an invariant and [`TranslationError::UnboundVariable`] for a missing parameter.
pub fn translate_return_invariant<'ctx>(
    instantiation: AxiomInstantiation,
    parameters: &VariableBindings<'ctx>,
    ctx: &SmtCtx<'ctx>,
    func: &FuncDecl,
    name: &str,
) -> Result<Option<Bool<'ctx>>, TranslationError> {
    let args = parameter_values(ctx, func, parameters)?;
    let app = ctx.function_encoder().translate_call(ctx, func, args);
    let Some(invariant) = app.smt_invariant() else {
        return Ok(None);
    };

    let mut meta = QuantifierMeta::new(name);
    meta.weight = Weight::DEFAULT;
    meta.set_patterns(generate_patterns(
        name,
        instantiation,
        &app.into_dynamic(ctx),
    ));
    Ok(Some(parameters.smt_scope(ctx).forall(&meta, &invariant)))
}

/// Applying a function, converting from our types to Z3 types.
pub fn translate_plain_call<'ctx>(
    ctx: &SmtCtx<'ctx>,
    name: Ident,
    return_ty: &TyKind,
    args: Vec<Symbolic<'ctx>>,
) -> Symbolic<'ctx> {
    let args = args.into_iter().map(|s| s.into_dynamic(ctx)).collect_vec();
    let args = args.iter().map(|d| d as &dyn Ast<'ctx>).collect_vec();
    let res_dynamic = ctx.uninterpreteds().apply_function(name, &args);
    Symbolic::from_dynamic(ctx, return_ty, &res_dynamic)
}

/// Builds the domain (parameter list) for `func`. If requested, the fuel parameter is
/// implicitly added as the first parameter.
pub fn translate_func_domain<'a>(
    ctx: &SmtCtx<'a>,
    func: &FuncDecl,
    add_fuel: bool,
) -> Vec<Sort<'a>> {
    let mut domain = if add_fuel {
        vec![ctx.fuel_factory().sort().clone()]
    } else {
        vec![]
    };
    domain.extend(
        func.inputs
            .node
            .iter()
            .map(|param| ty_to_sort(ctx, &param.ty)),
    );
    domain
}

/// Creates an expression for a call to the func.
pub fn mk_call_expr(tcx: &TyCtx, func: &FuncDecl) -> Expr {
    let span = func.span.variant(SpanVariant::Encoding);
    let builder = ExprBuilder::new(span);

    builder.call(
        func.name,
        func.inputs
            .node
            .iter()
            .map(|param| builder.var(param.name, tcx)),
        tcx,
    )
}
