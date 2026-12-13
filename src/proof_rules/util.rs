//! Shared utility functions for proof rules

use std::cell::RefCell;

use ariadne::ReportKind;
use num::{BigInt, BigRational, Zero};

use crate::{
    ast::{
        Block, DeclKind, DeclRef, Diagnostic, Direction, Expr, ExprBuilder, ExprKind, FileId,
        Ident, Label, LitKind, Param, ProcDecl, Span, SpanVariant, Spanned, Stmt, StmtKind, Symbol,
        TyKind, VarDecl, VarKind,
        util::{VariableCollector, is_bot_lit, is_top_lit, remove_casts},
        visit::{VisitorMut, walk_stmt},
    },
    front::tycheck::TycheckError,
    opt::constfold::is_one_lit,
    slicing::{wrap_with_error_message, wrap_with_success_message},
    tyctx::TyCtx,
};

use super::{
    GeneratedEncoding, ProcInfo,
    calculus::{CalculusType, FixpointKind},
};

/// The starting expectation shared by finite unrolling and ω-invariants.
/// A custom starting value needs an independent justification of its bound.
pub struct Terminator {
    pub value: Expr,
    semantics: FixpointKind,
    matches_default: bool,
}

impl Terminator {
    pub fn resolve(
        calculus: Option<CalculusType>,
        proc_direction: Direction,
        explicit: Option<&Expr>,
        span: Span,
    ) -> Self {
        // without a calculus, a recognized literal selects the semantics
        let literal = explicit.and_then(|e| {
            if is_bot_lit(e) {
                Some(FixpointKind::Least)
            } else if is_one_lit(e) {
                Some(FixpointKind::Greatest { one_bounded: true })
            } else if is_top_lit(e) {
                Some(FixpointKind::Greatest { one_bounded: false })
            } else {
                None
            }
        });
        let semantics = calculus
            .map(CalculusType::fixpoint_kind)
            .or(literal)
            .unwrap_or_else(|| {
                proc_direction.map(
                    FixpointKind::Least,
                    FixpointKind::Greatest { one_bounded: false },
                )
            });
        Self {
            value: explicit
                .cloned()
                .unwrap_or_else(|| semantics.terminator(ExprBuilder::new(span))),
            semantics,
            matches_default: explicit.is_none() || literal == Some(semantics),
        }
    }

    pub fn direction(&self) -> Direction {
        self.semantics.unfolding_direction()
    }

    pub fn finish(self, annotation: Ident, block: Block) -> GeneratedEncoding {
        let mut encoding = GeneratedEncoding::inline(block, self.direction());
        if !self.matches_default {
            let span = self.value.span;
            let expected = remove_casts(&self.semantics.terminator(ExprBuilder::new(span)));
            let bound = self.direction().map("a lower", "an upper");
            encoding.diagnostics.push(
                Diagnostic::new(ReportKind::Warning, span)
                    .with_code(lsp_types::NumberOrString::String("terminator-mismatch".to_owned()))
                    .with_message(format!(
                        "Terminator for `@{annotation}` differs from the default"
                    ))
                    .with_label(Label::new(span).with_message(format!("Omit this argument to use `{expected}`")))
                    .with_note(format!(
                        "Caesar uses this expression without checking whether it is {bound} bound on the {} fixed point.",
                        self.semantics
                    )),
            );
        }
        encoding
    }
}

/// A loop whose guard and body have been checked by the front end.
#[derive(Clone, Copy)]
pub struct WhileLoop<'a> {
    pub guard: &'a Expr,
    pub body: &'a Block,
}

impl WhileLoop<'_> {
    pub fn variables(self) -> VariableCollector {
        let mut variables = VariableCollector::from_expr(self.guard);
        variables.add_stmts(&self.body.node);
        variables
    }

    /// Execute the body and its continuation if the guard holds.
    pub fn iteration(self, span: Span, continuation: Vec<Stmt>) -> Stmt {
        let mut body = self.body.clone();
        body.node.extend(continuation);
        Spanned::new(
            span,
            StmtKind::If(self.guard.clone(), body, Spanned::new(span, vec![])),
        )
    }

    pub fn unroll(self, span: Span, k: usize, mut continuation: Vec<Stmt>) -> Vec<Stmt> {
        for _ in 0..k {
            continuation = vec![self.iteration(span, continuation)];
        }
        continuation
    }
}

/// Assert the loop-entry bound, havoc the given variables, and assume the invariant at the loop head.
/// Callers choose the modified variables and add any rule-specific diagnostic annotations.
pub fn encode_loop_spec(
    span: Span,
    entry_bound: &Expr,
    variables: Vec<Ident>,
    invariant: &Expr,
    direction: Direction,
) -> [Stmt; 4] {
    [
        Spanned::new(span, StmtKind::Assert(direction, entry_bound.clone())),
        Spanned::new(span, StmtKind::Havoc(direction, variables)),
        Spanned::new(span, StmtKind::Validate(direction)),
        Spanned::new(span, StmtKind::Assume(direction, invariant.clone())),
    ]
}

/// Constant program which always evaluates to the given expression.
/// Return `[assert, assume]` so callers can attach diagnostic messages to either statement.
pub fn hey_const(span: Span, expr: &Expr, direction: Direction, tcx: &TyCtx) -> [Stmt; 2] {
    let builder = ExprBuilder::new(span);
    let extreme_lit = match direction {
        Direction::Up => builder.top_lit(tcx.spec_ty()),
        Direction::Down => builder.bot_lit(tcx.spec_ty()),
    };
    [
        Spanned::new(span, StmtKind::Assert(direction, expr.clone())),
        Spanned::new(span, StmtKind::Assume(direction, extreme_lit)),
    ]
}

/// Finish one loop iteration with its body postexpectation and slicing messages.
pub fn encode_iteration_post(
    span: Span,
    post: &Expr,
    direction: Direction,
    tcx: &TyCtx,
    error_message: &str,
) -> Vec<Stmt> {
    let [assert, assume] = hey_const(span, post, direction, tcx);
    vec![
        wrap_with_error_message(assert, error_message),
        wrap_with_success_message(assume, "while could be an if statement"),
    ]
}

/// Get the init versions of the given idents and declare them
pub fn get_init_idents(tcx: &TyCtx, span: Span, idents: &[Ident]) -> Vec<Ident> {
    let mut new_idents = vec![];
    for ident in idents.iter() {
        let ty = tcx.var_ty(*ident);

        let new_name = format!("init_{}", ident.name.to_owned());
        let new_ident = Ident {
            name: Symbol::intern(&new_name),
            span: ident.span.variant(SpanVariant::Encoding),
        };
        new_idents.push(new_ident);

        // If the init_variable is not already defined.
        if tcx.get(new_ident).is_none() {
            let var_decl = VarDecl {
                name: new_ident,
                ty,
                kind: VarKind::Input,
                span,
                created_from: Some(*ident),
            };
            let decl = DeclRef::new(var_decl);
            tcx.declare(DeclKind::VarDecl(decl.clone()));
        }
    }

    new_idents
}

/// Declare the init_ inputs for the modified variables.
/// Return these inputs and the assignments initializing the modified variables.
pub fn encode_initial_state(
    tcx: &TyCtx,
    span: Span,
    variables: &[Ident],
) -> (Vec<Ident>, Vec<Stmt>) {
    let inputs = get_init_idents(tcx, span, variables);
    let builder = ExprBuilder::new(span);
    let values = inputs
        .iter()
        .map(|ident| builder.var(*ident, tcx))
        .collect();
    let assignments = multiple_assign(span, variables.to_vec(), values);
    (inputs, assignments)
}

/// Construct multiple [`StmtKind::Assign`] expressions sequentially
pub fn multiple_assign(span: Span, lhses: Vec<Ident>, rhses: Vec<Expr>) -> Vec<Stmt> {
    assert_eq!(lhses.len(), rhses.len());
    let mut buf: Vec<Stmt> = vec![];
    lhses.iter().zip(rhses).for_each(|(lhs, rhs)| {
        let stmt = Spanned::new(span, StmtKind::Assign(vec![*lhs], rhs));
        buf.push(stmt);
    });
    buf
}

/// Construct an expression from the given expression
/// in which all variables given in the variables input are replaced by init versions of the corresponding variable
pub fn to_init_expr(tcx: &TyCtx, span: Span, expr: &Expr, variables: &[Ident]) -> Expr {
    let builder = ExprBuilder::new(span);

    // Construct "init_{}" versions of variables in the invariant parameters and transform them into expressions
    let init_expressions: Vec<Expr> = get_init_idents(tcx, span, variables)
        .iter()
        .map(|ident| builder.var(*ident, tcx))
        .collect();

    // To substitute the variables with init versions, create a mapping by zipping the two vectors
    let init_mapping: Vec<(Ident, Expr)> =
        variables.iter().copied().zip(init_expressions).collect();

    // Construct the version of the invariant with all variables substituted by init versions
    let new_expr: Expr = builder.subst(expr.clone(), init_mapping);

    new_expr
}

/// Construct and declare a [`DeclKind::ProcDecl`] instance with the given arguments
pub fn generate_proc(
    span: Span,
    proc_info: ProcInfo,
    base_proc_ident: Ident,
    tcx: &TyCtx,
) -> DeclKind {
    // construct the name of the new procedure by appending the proc name to the base proc name
    let ident = Ident::with_dummy_file_span(
        Symbol::intern(format!("{}_{}", base_proc_ident.name, proc_info.name).as_str()),
        span.file(),
    );
    // get a fresh ident to avoid name conflicts
    let name = tcx.fresh_ident(ident, ident.span.variant(SpanVariant::Encoding));

    let decl = DeclKind::ProcDecl(DeclRef::new(ProcDecl {
        direction: proc_info.direction,
        // TODO: replace the dummy span with a proper span
        name,
        inputs: Spanned::new(span, proc_info.inputs),
        outputs: Spanned::new(span, proc_info.outputs),
        spec: proc_info.spec,
        body: RefCell::new(Some(proc_info.body)),
        span,
        calculus: None,
    }));

    tcx.declare(decl.clone());

    decl
}

pub fn lit_rational(expr: &Expr) -> BigRational {
    match &expr.kind {
        ExprKind::Lit(lit) => match lit {
            LitKind::Frac(value) => {
                return value.clone();
            }
            LitKind::UInt(value) => {
                return BigInt::from(value.clone()).into();
            }
            _ => return BigRational::zero(),
        },
        ExprKind::Cast(inner) => return lit_rational(inner),
        _ => (),
    };
    unreachable!()
}

/// The depth is a HeyVL `UInt` literal but counts copies of the loop body in memory.
pub fn loop_depth(expr: &Expr) -> Result<usize, TycheckError> {
    let ExprKind::Lit(LitKind::UInt(value)) = &expr.kind else {
        unreachable!("expected a UInt literal after checking annotation arguments")
    };
    usize::try_from(value).map_err(|_| TycheckError::InvalidArgument {
        span: expr.span,
        message: "Loop depth k is too large for this platform.",
    })
}

/// Construct a [`Param`] for intrinsic annotations
pub fn intrinsic_param(file: FileId, name: &str, ty: TyKind, literal_only: bool) -> Param {
    Param {
        // TODO: replace the dummy span with a proper span
        name: Ident::with_dummy_file_span(Symbol::intern(name), file),
        ty: Box::new(ty),
        literal_only,
        span: Span::dummy_file_span(file),
    }
}

/// Construct [`Param`]s with the given [`Ident`]s. The idents must be declared before.
pub fn params_from_idents(idents: Vec<Ident>, tcx: &TyCtx) -> Vec<Param> {
    let mut buf: Vec<Param> = vec![];
    for ident in idents.iter() {
        if let DeclKind::VarDecl(var_ref) = tcx.get(*ident).unwrap().as_ref() {
            let var_ref = var_ref.clone();
            let var = var_ref.borrow();

            buf.push(Param {
                name: *ident,
                ty: Box::new(var.ty.clone()),
                literal_only: false,
                span: ident.span,
            })
        }
    }
    buf
}

/// Switch demonic choices to angelic choices for `awp`.
pub(super) struct AwpEncoder;

impl VisitorMut for AwpEncoder {
    type Err = ();

    fn visit_stmt(&mut self, stmt: &mut Stmt) -> Result<(), Self::Err> {
        walk_stmt(self, stmt)?;
        match &mut stmt.node {
            StmtKind::Demonic(lhs, rhs) => {
                stmt.node = StmtKind::Angelic(lhs.clone(), rhs.clone());
            }
            StmtKind::Havoc(direction @ Direction::Down, _) => *direction = Direction::Up,
            _ => {}
        }
        Ok(())
    }
}
