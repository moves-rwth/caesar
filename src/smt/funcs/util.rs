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
        funcs::axiomatic::{AxiomInstantiation, PartialEncoding},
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

/// Bind additional SMT variables in the defining equation, inside the quantifier over its inputs.
pub fn translate_equational_axiom<'ctx>(
    ctx: &SmtCtx<'ctx>,
    instantiation: AxiomInstantiation,
    mut inputs: SmtScope<'ctx>,
    partial: PartialEncoding,
    head: TranslatedExpr<'ctx, Symbolic<'ctx>>,
    body: TranslatedExpr<'ctx, Symbolic<'ctx>>,
    mut meta: QuantifierMeta<'ctx>,
) -> Vec<Bool<'ctx>> {
    let head_term = head.term.into_dynamic(ctx);
    let body_term = body.term.into_dynamic(ctx);

    meta.set_patterns(generate_patterns(
        &meta.user_name,
        instantiation,
        &head_term,
    ));
    let mut locals = head.locals;
    locals.append(&body.locals);
    let equality = head_term.smt_eq(&body_term);
    let local_meta = QuantifierMeta::local_definitions();
    let equation = locals.exists(&local_meta, &equality);
    if partial == PartialEncoding::Partial || inputs.constraints().is_empty() {
        return vec![inputs.forall(&meta, &equation)];
    }

    // local definitions require well-typed inputs, even when the equation is strengthened to all inputs.
    if locals.is_empty() {
        inputs.clear_constraints();
        return vec![inputs.forall(&meta, &equation)];
    }
    let typed = inputs.forall(&meta, &equation);
    let valid_inputs = Bool::and(ctx.ctx(), &inputs.constraints().iter().collect_vec());
    inputs.clear_constraints();
    locals.clear_constraints();
    let outside = valid_inputs
        .not()
        .implies(&locals.exists(&local_meta, &equality));
    vec![typed, inputs.forall(&meta, &outside)]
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
