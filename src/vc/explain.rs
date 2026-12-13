//! Computation of weakest (liberal) pre-expectations and variants for
//! explanations of how expectation-based reasoning works. These are not used by
//! Caesar internally, but rather used for visualizations in VSCode that are
//! used for teaching.

use std::mem;

use itertools::Itertools;
use z3::{Config, Context};

use super::{
    subst::apply_subst,
    vcgen::{Vcgen, unsupported_stmt_diagnostic},
};
use crate::{
    ast::{
        BinOpKind, Block, DeclKind, DeclRef, Direction, Expr, ExprBuilder, Files, Ident, ProcDecl,
        Span, Spanned, Stmt, StmtKind, Symbol, TyKind, visit::VisitorMut,
    },
    driver::error::CaesarError,
    intrinsic::annotations::{AnnotationKind, Calculus},
    opt::{constfold::ConstFold, unfolder::Unfolder},
    pretty::Doc,
    proof_rules::{
        self, EncodingEnvironment, InvariantAnnotation, UnrollAnnotation, encode_unroll,
        get_proc_calculus, hey_const, infer_fixpoint_kind, negations::DirectionTracker,
        select_terminator,
    },
    resource_limits::LimitsRef,
    smt::{DepConfig, SmtCtx, funcs::axiomatic::AxiomaticFunctionEncoder},
    tyctx::TyCtx,
};

/// Stores the formatted expressions for successive simplification steps.
#[derive(Debug)]
pub struct ExprExplanation {
    pub span: Span,
    is_block_itself: bool,
    block: Option<Span>,
    steps: Vec<Result<Doc, ExpressionTooLarge>>,
}

#[derive(Clone, Copy, Debug, thiserror::Error)]
#[error("[Expression too large to display]")]
struct ExpressionTooLarge;

/// Count shared subexpressions once per occurrence, as the pretty printer does.
fn displayable_expr(expr: Expr) -> Result<Expr, ExpressionTooLarge> {
    const MAX_NODES: usize = 1_000;
    let mut pending = vec![&expr];
    let mut visited = 0;
    while let Some(expr) = pending.pop() {
        visited += 1;
        if visited > MAX_NODES {
            return Err(ExpressionTooLarge);
        }
        pending.extend(expr.children());
    }
    Ok(expr)
}

impl ExprExplanation {
    /// Format the steps for inline display and hovers, collapsing consecutive duplicates.
    pub fn render(self, files: &Files) -> RenderedExplanation {
        let steps = self
            .steps
            .into_iter()
            .map(|step| {
                const MAX_TEXT_LEN: usize = 16 * 1024;
                let pretty = step?;
                let one_line = format!("{}", pretty.pretty(usize::MAX));
                let hover = format!("{}", pretty.pretty(80));
                if one_line.len().max(hover.len()) > MAX_TEXT_LEN {
                    return Err(ExpressionTooLarge);
                }
                Ok((one_line, hover))
            })
            // keep each placeholder because it may represent a different oversized expression.
            .dedup_by(|a, b| matches!((a, b), (Ok(a), Ok(b)) if a == b))
            .map(|step| step.unwrap_or_else(|err| (err.to_string(), err.to_string())))
            .collect_vec();

        // a statement on the opening brace's line can only be explained on hover
        let inline_start = if let Some(block) = self.block {
            let (_, block_line, _) = files.get_human_span_start(block).unwrap();
            let (_, stmt_line, _) = files.get_human_span_start(self.span).unwrap();
            let space = stmt_line.saturating_sub(block_line + 1);
            steps.len().saturating_sub(space)
        } else {
            0
        };
        RenderedExplanation {
            is_block: self.is_block_itself,
            steps,
            inline_start,
        }
    }
}

#[derive(Debug)]
pub struct RenderedExplanation {
    pub is_block: bool,
    steps: Vec<(String, String)>,
    inline_start: usize,
}

impl RenderedExplanation {
    /// Steps that fit inside the block, starting just above the statement and moving up.
    pub fn inline_steps(&self) -> &[(String, String)] {
        &self.steps[self.inline_start..]
    }

    /// The full calculation in display order, with the final result at the top.
    pub fn hover_steps(&self) -> impl ExactSizeIterator<Item = &str> {
        self.steps.iter().rev().map(|(_, hover)| hover.as_str())
    }
}

/// Data structure to track all vc explanation information that is generated
/// during vc generation.
///
/// It is important that the `direction` field is correctly updated to ensure
/// that the encodings are done with respect to the correct direction when using
/// negation statements.
#[derive(Debug, Default)]
pub struct VcExplanation {
    /// The direction is needed to run proof rule encodings in explanations.
    pub direction: DirectionTracker,
    /// The enclosing procedure's calculus determines implicit loop terminators.
    calculus: Option<Calculus>,
    /// A stack of explanations for expressions.
    exprs: Vec<ExprExplanation>,
    /// The current block limits where steps can appear inline.
    current_block: Option<Span>,
}

impl VcExplanation {
    pub fn new(direction: Direction) -> Self {
        Self {
            direction: DirectionTracker::new(direction),
            ..Default::default()
        }
    }

    /// Adds an explanation step.
    /// Steps for the same span must be added consecutively.
    pub fn add_expr(&mut self, tcx: &TyCtx, span: Span, expr: Expr, is_block_itself: bool) {
        self.add_step(tcx, span, displayable_expr(expr), is_block_itself);
    }

    fn add_step(
        &mut self,
        tcx: &TyCtx,
        span: Span,
        step: Result<Expr, ExpressionTooLarge>,
        is_block_itself: bool,
    ) {
        let step = step.map(|expr| expr.pretty_heyvl(tcx));
        if let Some(last) = self.exprs.last_mut()
            && last.span == span
        {
            assert_eq!(last.block, self.current_block);
            last.steps.push(step);
            return;
        }
        self.exprs.push(ExprExplanation {
            span,
            is_block_itself,
            block: self.current_block,
            steps: vec![step],
        });
    }

    pub fn set_block_span(&mut self, span: Option<Span>) -> Option<Span> {
        mem::replace(&mut self.current_block, span)
    }
}

impl IntoIterator for VcExplanation {
    type Item = ExprExplanation;
    type IntoIter = std::vec::IntoIter<ExprExplanation>;

    fn into_iter(self) -> Self::IntoIter {
        self.exprs.into_iter()
    }
}

/// Explain an expression with substitutions. This will add the expression
/// itself and the expression with applied substitutions to the explanations.
/// Finally, simplifications are applied (then the modified expression should be
/// added to explanations by the caller).
pub(super) fn explain_subst(
    vcgen: &mut Vcgen,
    span: Span,
    expr: &mut Expr,
) -> Result<(), CaesarError> {
    if let Some(explanation) = &mut vcgen.explanation {
        let original = displayable_expr(expr.clone());
        explanation.add_step(vcgen.tcx, span, original.clone(), false);

        // skip eager substitution if the original is too large to display.
        // the unfolder can still simplify it below.
        let substituted = match original {
            Ok(mut original) => {
                apply_subst(vcgen.tcx, &mut original, &vcgen.limits_ref)?;
                displayable_expr(original)
            }
            Err(err) => Err(err),
        };
        if let Ok(substituted) = &substituted {
            *expr = substituted.clone();
        }
        explanation.add_step(vcgen.tcx, span, substituted, false);

        // almost done!
        // - run the unfolder for SMT-based simplifications
        let ctx = Context::new(&Config::default());
        let smt_ctx = SmtCtx::new(
            &ctx,
            vcgen.tcx,
            Box::new(AxiomaticFunctionEncoder::default()),
            DepConfig::SpecsOnly,
        );
        let mut unfolder = Unfolder::new(vcgen.limits_ref.clone(), &smt_ctx);
        unfolder.visit_expr(expr)?;

        // - run our const folder for further simplifications
        let mut constfold = ConstFold;
        let _ = constfold.visit_expr(expr); // ignore potential errors

        // the last value will be added to the explanations automatically in vcgen_stmt
    }
    Ok(())
}

pub(super) fn explain_annotated_while(
    vcgen: &mut Vcgen,
    stmt: &Stmt,
    post: &Expr,
) -> Result<Expr, CaesarError> {
    if let StmtKind::Annotation(anno_span, ident, args, inner_stmt) = &stmt.node
        && let StmtKind::While(_, body) = &inner_stmt.node
        && let DeclKind::AnnotationDecl(AnnotationKind::Encoding(anno_ref)) =
            vcgen.tcx.get(*ident).unwrap().as_ref()
    {
        if anno_ref
            .as_any()
            .downcast_ref::<InvariantAnnotation>()
            .is_some()
        {
            return explain_park_induction(vcgen, &args[0], body);
        }

        if let Some(annotation) = anno_ref.as_any().downcast_ref::<UnrollAnnotation>() {
            return explain_unroll(
                vcgen, annotation, inner_stmt, args, stmt.span, *anno_span, post,
            );
        }
    }

    Err(unsupported_stmt_diagnostic(stmt).into())
}

/// Explain verification condition of a declaration. Right now, this only
/// returns `Some` for [`DeclKind::ProcDecl`].
pub fn explain_decl_vc(
    tcx: &TyCtx,
    decl_kind: &DeclKind,
    limits_ref: &LimitsRef,
) -> Result<Option<VcExplanation>, CaesarError> {
    if let DeclKind::ProcDecl(decl_ref) = decl_kind {
        let proc = decl_ref.borrow();
        let body = proc.body.borrow();
        if let Some(ref body) = *body {
            let post = fold_spec(&proc, proc.ensures());
            let calculus = get_proc_calculus(&proc, tcx).map_err(|err| err.diagnostic())?;
            let res =
                explain_vc_with_calculus(tcx, body, post, proc.direction, calculus, limits_ref)?;
            return Ok(Some(res));
        }
    }
    Ok(None)
}

/// Explain verification condition generation of a [`Block`] given a post.
pub fn explain_raw_vc(
    tcx: &TyCtx,
    block: &Block,
    post: Expr,
    direction: Direction,
    limits_ref: &LimitsRef,
) -> Result<VcExplanation, CaesarError> {
    explain_vc_with_calculus(tcx, block, post, direction, None, limits_ref)
}

fn explain_vc_with_calculus(
    tcx: &TyCtx,
    block: &Block,
    post: Expr,
    direction: Direction,
    calculus: Option<Calculus>,
    limits_ref: &LimitsRef,
) -> Result<VcExplanation, CaesarError> {
    let mut explanation = VcExplanation::new(direction);
    explanation.calculus = calculus;
    let mut vcgen = Vcgen::new(tcx, limits_ref, Some(explanation));
    vcgen.vcgen_block(block, post)?;
    Ok(vcgen.explanation.unwrap())
}

fn explain_park_induction(
    vcgen: &mut Vcgen,
    invariant: &Expr,
    body: &Block,
) -> Result<Expr, CaesarError> {
    let _inner_pre = vcgen.vcgen_block(body, invariant.clone());
    Ok(invariant.clone())
}

fn explain_unroll(
    vcgen: &mut Vcgen,
    annotation: &UnrollAnnotation,
    loop_stmt: &Stmt,
    args: &[Expr],
    stmt_span: Span,
    call_span: Span,
    post: &Expr,
) -> Result<Expr, CaesarError> {
    let k = proof_rules::lit_u128(&args[0]);
    let explanation = vcgen.explanation.as_ref().unwrap();
    let direction = *explanation.direction;
    let enc_env = EncodingEnvironment {
        // this name is not used during unrolling, so we use a dummy
        base_proc_ident: Ident::with_dummy_span(Symbol::intern("unroll_env")),
        stmt_span,
        call_span,
        direction,
        calculus: explanation.calculus,
    };
    let semantics = infer_fixpoint_kind(annotation, enc_env.calculus, direction, args);
    let terminator = select_terminator(semantics, args.get(1), ExprBuilder::new(call_span));

    // 1. generate the explanations for the loop body in k-1 iterations
    if k > 0 {
        let prev_iter_expr = vcgen_unroll(vcgen, loop_stmt, &enc_env, post, k - 1, &terminator)?;

        if let StmtKind::While(_d, body) = &loop_stmt.node {
            // we do not use the pre-vc of the initial iteration, but the generated
            // explanations are stored in `vcgen`.
            let _inner_pre = vcgen.vcgen_block(body, prev_iter_expr);
        } else {
            unreachable!();
        }
    }

    // 2. compute the pre-vc of of unrolling

    // unroll the loop
    let temp_vcgen = Vcgen::new(vcgen.tcx, &vcgen.limits_ref, None);
    let mut return_expr = vcgen_unroll(&temp_vcgen, loop_stmt, &enc_env, post, k, &terminator)?;

    // apply substitutions and simplify the pre-vc of the unrolled loop, add it
    // to our explanations in `vcgen`.
    explain_subst(vcgen, stmt_span, &mut return_expr)?;

    Ok(return_expr)
}

/// Generate the verification conditions for unrolling of depth `k`.
///
/// This is used for the explanations inside the loop body (with `k-1`) and for
/// the pre of the unrolled loop (with `k`).
fn vcgen_unroll(
    vcgen: &Vcgen<'_>,
    loop_stmt: &Stmt,
    enc_env: &EncodingEnvironment,
    post: &Expr,
    k: u128,
    terminator: &Expr,
) -> Result<Expr, CaesarError> {
    let mut temp_vcgen = Vcgen::new(vcgen.tcx, &vcgen.limits_ref, None);
    let unrolled_stmts = encode_unroll(
        enc_env,
        loop_stmt,
        k,
        hey_const(enc_env.call_span, terminator, enc_env.direction, vcgen.tcx).into(),
    );
    let unrolled_block = Spanned::new(enc_env.stmt_span, unrolled_stmts);
    temp_vcgen.vcgen_block(&unrolled_block, post.clone())
}

/// To explain a proc call, we just return the pre with the parameters
/// substituted.
pub(super) fn explain_proc_call(
    decl_ref: &DeclRef<ProcDecl>,
    args: &[Expr],
    builder: &ExprBuilder,
) -> Expr {
    let decl = decl_ref.borrow();
    builder.subst(
        fold_spec(&decl, decl.requires()),
        decl.inputs
            .node
            .iter()
            .zip(args)
            .map(|(param, arg)| (param.name, arg.clone())),
    )
}

/// Fold a list of specification parts (either requires or ensures) into a
/// single expression depending on the proc direction.
fn fold_spec<'a>(proc: &'a ProcDecl, spec: impl IntoIterator<Item = &'a Expr>) -> Expr {
    let expr_builder = ExprBuilder::new(Span::dummy_span());
    let bin_op = proc.direction.map(BinOpKind::Inf, BinOpKind::Sup);
    spec.into_iter()
        .cloned()
        .reduce(|acc, e| expr_builder.binary(bin_op, Some(TyKind::EUReal), acc, e))
        .unwrap_or_else(|| match proc.direction {
            Direction::Down => expr_builder.top_lit(&TyKind::EUReal),
            Direction::Up => expr_builder.bot_lit(&TyKind::EUReal),
        })
}
