//! Caesar eliminates the quantitative quantifiers `inf` and `sup` from verification conditions in the [supported fragment](#completeness).
//! Each remaining `EUReal` extremum needs quantified axioms for a fresh uninterpreted symbol.
//! For nested extrema, that symbol can depend on surrounding bound variables.
//!
//! **Soundness.** Rewriting `e(x)` gives `e′(x, v)` with fresh free variables `v`.
//! The equivalences hold for every assignment to the original free variables `x` and every `r` of the same type as `e`.
//!
//! ```text
//! Lower-bound rewrite    r ≤ e(x)  ⇔  ∀ v. r ≤ e′(x, v)
//! Upper-bound rewrite    e(x) ≤ r  ⇔  ∀ v. e′(x, v) ≤ r
//! ```
//!
//! # Lower and upper bounds
//!
//! The *polarity* is the direction of the bound, initially lower for a `proc` and upper for a `coproc`.
//!
//! A lower bound on an infimum and an upper bound on a supremum must each hold for every value of the body.
//! To *open* either quantifier, substitute its variable `x` by a fresh variable `v`.
//! At the top level the *opened variable* `v` stays free.
//!
//! | Bound on the extremum | Equivalent check on the body |
//! | --- | --- |
//! | `r ≤ (inf x. e)` | `∀ v. r ≤ e[x ↦ v]` |
//! | `(sup x. e) ≤ r` | `∀ v. e[x ↦ v] ≤ r` |
//!
//! Implication reverses order in its left operand.
//! A lower-bound check on `a → b` therefore checks an upper bound on `a` and a lower bound on `b`.
//! This opens both quantifiers in `(sup x. f(x)) → (inf y. g(y))` directly.
//!
//! An `ite` condition `p` must keep its truth value for every assignment.
//! If a lower-bound rewrite opens variables `v` in `p`, then `p ⇔ ∀ v. p′`.
//! Thus `ite(p, a, b)` uses `∀ v. p′` as its new condition.
//! For `∀ x. p` and `∃ x. p`, the same rule rewrites `p` and preserves the quantifier and its triggers.
//!
//! A non-strict comparison admits direct opening in a lower-bound check.
//! Its negation is a strict comparison and admits direct opening in an upper-bound check.
//! The opposite direction binds the opened variables locally with `∀` for non-strict comparisons and `∃` for strict comparisons.
//!
//! # Opening via a bound
//!
//! A lower-bound check can also open a supremum by writing it as the infimum of all its upper bounds.
//! The infimum rule is dual.
//!
//! ```text
//! sup x. e = inf u. ite(∀ x. e ≤ u, u, ∞)
//! inf x. e = sup ℓ. ite(∀ x. ℓ ≤ e, ℓ, 0)
//! ```
//!
//! In the first rule, the new `inf u` opens directly.
//! In the *bound guard* `∀ x. e ≤ u`, the recursive upper-bound check gives a rewritten body `e′` and opened variables `v`.
//!
//! ```text
//! After opening u      ite(∀ x.    e  ≤ u, u, ∞)
//! After rewriting e    ite(∀ x, v. e′ ≤ u, u, ∞)
//! ```
//!
//! The guard binds `v`, while `u` stays open at this level.
//!
//! # Completeness
//!
//! The grammar gives the lower-bound fragment `L` and upper-bound fragment `U` for well-typed `Bool` and `EUReal` expressions.
//! Each `ite` condition `p` is a Boolean expression in `L`.
//! Leaves `a` and coefficients `c` are quantifier-free.
//! In a product, the pass visits one factor if it can show that the other (`c` below) is finite.
//!
//! ```text
//! L ::= a | L + L | c * L | L ⊓ L | L ⊔ L | ite(p, L, L)
//!     | L ∧ L | L ∨ L | U → L | U ↘ L | !U | cmp
//!     | ∀ x. L | ∃ x. L | inf x. L | sup x. U
//!
//! U ::= a | U + U | c * U | U ⊓ U | U ⊔ U | ite(p, U, U)
//!     | U ∧ U | U ∨ U | L ← U | L ↖ U | ~L | cmp
//!     | ∀ x. L | ∃ x. L | sup x. U | inf x. L
//!
//! cmp ::= U ≤ L | L ≥ U | L < U | U > L
//! ```
//!
//! Parentheses and casts preserve polarity.
//! Recursion stops at call arguments.
//!
//! - **No quantitative quantifiers** remain in either fragment, even when `inf` and `sup` alternate.
//! - **Boolean quantifiers** in the input stay in place.
//!   Bound guards and local rewrites of Boolean expressions can introduce further quantifiers.
//! - **For quantifier-free output**, start with no Boolean quantifiers and use only direct openings.
//!   The `ite` conditions and comparisons rewritten in the opposite direction must also be quantifier-free.
//!
//! # Formula size
//!
//! The output has size `O(n)` for an input formula of size `n`, counting bindings and repeated occurrences.
//! Each bound rewrite adds a constant number of operators and uses the body once.
//!
//! A HeyVL formula with `b` variable bindings in its `inf` and `sup` quantifiers needs at most `b` fresh variables.
//! Opening via a bound needs just one fresh variable for the entire quantifier.

use indexmap::IndexSet;
use tracing::debug;

use crate::{
    ast::{
        BinOpKind, Direction, Expr, ExprBuilder, ExprData, ExprKind, LitKind, QuantAnn,
        QuantOpKind, QuantVar, Span, SpanVariant, Spanned, TyKind, UnOpKind, VarKind,
    },
    driver::quant_proof::QuantVcProveTask,
    tyctx::TyCtx,
};

pub struct Qelim<'tcx> {
    tcx: &'tcx mut TyCtx,
    /// Fresh variables opened in this visit, free at the top level or bound in the enclosing Boolean expression.
    opened_vars: Vec<QuantVar>,
}

impl<'tcx> Qelim<'tcx> {
    pub fn new(tcx: &'tcx mut TyCtx) -> Self {
        Qelim {
            tcx,
            opened_vars: Vec::new(),
        }
    }

    /// Open quantifiers for a lower bound in a `proc` or an upper bound in a `coproc`.
    pub fn rewrite_vc(&mut self, vc: &mut QuantVcProveTask) {
        self.rewrite_for_bound(&mut vc.expr, vc.direction);
        self.opened_vars.clear();
    }

    /// Preserve `r ≤ e ⇔ ∀ v. r ≤ e′` in `Down` and `e ≤ r ⇔ ∀ v. e′ ≤ r` in `Up`.
    fn rewrite_for_bound(&mut self, expr: &mut Expr, polarity: Direction) {
        use BinOpKind::*;
        use Direction::{Down, Up};

        if !matches!(expr.ty.as_ref().unwrap(), TyKind::Bool | TyKind::EUReal) {
            return;
        }
        let expr_data: &mut ExprData = expr;
        match &mut expr_data.kind {
            ExprKind::Var(_) => {}
            ExprKind::Call(_, _) => {}
            ExprKind::Ite(condition, then_expr, else_expr) => {
                self.rewrite_predicate(condition, Down);
                self.rewrite_for_bound(then_expr, polarity);
                self.rewrite_for_bound(else_expr, polarity);
            }
            ExprKind::Binary(op, lhs, rhs) => match (polarity, op.node) {
                (_, Add | And | Or | Inf | Sup) => {
                    self.rewrite_for_bound(lhs, polarity);
                    self.rewrite_for_bound(rhs, polarity);
                }
                (_, Mul) if is_known_finite(lhs) => self.rewrite_for_bound(rhs, polarity),
                (_, Mul) if is_known_finite(rhs) => self.rewrite_for_bound(lhs, polarity),
                (Down, Le | Impl | Compare) | (Up, Lt | CoImpl | CoCompare) => {
                    self.rewrite_for_bound(lhs, polarity.toggle());
                    self.rewrite_for_bound(rhs, polarity);
                }
                (Down, Ge) | (Up, Gt) => {
                    self.rewrite_for_bound(lhs, polarity);
                    self.rewrite_for_bound(rhs, polarity.toggle());
                }
                (Up, Le | Ge) | (Down, Lt | Gt) => self.rewrite_predicate(expr, polarity.toggle()),
                _ => {}
            },
            ExprKind::Unary(op, operand) => match (polarity, op.node) {
                (Down, UnOpKind::Not) | (Up, UnOpKind::Non) => {
                    self.rewrite_for_bound(operand, polarity.toggle());
                }
                (_, UnOpKind::Parens) => self.rewrite_for_bound(operand, polarity),
                _ => {}
            },
            ExprKind::Cast(inner) => self.rewrite_for_bound(inner, polarity),
            ExprKind::Quant(op, vars, ann, body) => match (polarity, op.node) {
                (_, QuantOpKind::Forall | QuantOpKind::Exists) => {
                    self.rewrite_predicate(body, Down)
                }
                (Down, QuantOpKind::Inf) | (Up, QuantOpKind::Sup) => {
                    self.rewrite_for_bound(body, polarity);
                    *expr = self.open_extremum_directly(expr_data.span, vars, body.clone());
                }
                (Down, QuantOpKind::Sup) | (Up, QuantOpKind::Inf)
                    if expr_data.ty == Some(TyKind::EUReal) =>
                {
                    *expr = self.open_extremum_via_bound(op, vars, ann, body.clone());
                }
                _ => {}
            },
            ExprKind::Subst(..) => panic!("cannot handle subst"),
            ExprKind::Lit(_) => {}
        }
    }

    /// Replace `p` by the equivalent `∀ v. p′` in `Down` or `∃ v. p′` in `Up`, where `v` are the variables opened in `p`.
    fn rewrite_predicate(&mut self, predicate: &mut Expr, polarity: Direction) {
        let opened_vars = self.rewrite_and_collect_opened_vars(predicate, polarity);
        if !opened_vars.is_empty() {
            let builder = ExprBuilder::new(predicate.span.variant(SpanVariant::Qelim));
            *predicate = builder.quant_with_ann(
                polarity.map(QuantOpKind::Forall, QuantOpKind::Exists),
                opened_vars,
                QuantAnn {
                    mbqi: true,
                    ..QuantAnn::default()
                },
                predicate.clone(),
            );
        }
    }

    /// Return only the variables opened while rewriting `expr` so the caller can bind them locally.
    fn rewrite_and_collect_opened_vars(
        &mut self,
        expr: &mut Expr,
        polarity: Direction,
    ) -> Vec<QuantVar> {
        let start = self.opened_vars.len();
        self.rewrite_for_bound(expr, polarity);
        self.opened_vars.split_off(start)
    }

    /// Replace this extremum by its body, substituting a fresh variable for each distinct quantified variable.
    /// Each copy of an extremum needs its own fresh variables, even when the copies share a [`QuantVar::Fresh`] declaration.
    fn open_extremum_directly(&mut self, span: Span, quant_vars: &[QuantVar], body: Expr) -> Expr {
        debug!(span=?span, quant_vars=?quant_vars, "eliminating quantifier");
        let span = span.variant(SpanVariant::Qelim);
        // havoc x, x binds x twice but needs only one substitution x -> x'.
        let idents: IndexSet<_> = quant_vars.iter().map(QuantVar::name).collect();
        let builder = ExprBuilder::new(span);
        builder.subst_by(body, idents, |ident| {
            let fresh_ident = self.tcx.clone_var(ident, span, VarKind::Quant);
            self.opened_vars.push(QuantVar::Shadow(fresh_ident));
            builder.var(fresh_ident, self.tcx)
        })
    }

    /// Replace the extremum by an `ite` over a fresh bound, recursively rewriting its body inside the guard.
    fn open_extremum_via_bound(
        &mut self,
        quant_op: &Spanned<QuantOpKind>,
        quant_vars: &[QuantVar],
        ann: &QuantAnn,
        body: Expr,
    ) -> Expr {
        let span = quant_op.span.variant(SpanVariant::Qelim);
        let builder = ExprBuilder::new(span);
        let (bound_prefix, comparison_op, fallback) = match quant_op.node {
            QuantOpKind::Sup => ("upper_bound", BinOpKind::Le, builder.infinity_lit()),
            QuantOpKind::Inf => (
                "lower_bound",
                BinOpKind::Ge,
                builder.bot_lit(&TyKind::EUReal),
            ),
            QuantOpKind::Forall | QuantOpKind::Exists => unreachable!(),
        };

        // The candidate bound belongs to the surrounding expression.
        let bound_var =
            self.tcx
                .declare_fresh_var(bound_prefix, span, TyKind::EUReal, VarKind::Quant);
        self.opened_vars.push(QuantVar::Shadow(bound_var));
        let bound = builder.var(bound_var, self.tcx);

        let mut comparison = builder.binary(comparison_op, Some(TyKind::Bool), body, bound.clone());
        let opened_vars = self.rewrite_and_collect_opened_vars(&mut comparison, Direction::Down);
        let guard = quantify_bound_guard(&builder, quant_vars, opened_vars, ann, comparison);
        builder.ite(Some(TyKind::EUReal), guard, bound, fallback)
    }
}

/// Bind the original `x` and newly opened `v` together as `∀ x, v. P`.
/// If the original quantifier has triggers, keep `∀ x. ∀ v. P` so its triggers only need to cover `x`.
fn quantify_bound_guard(
    builder: &ExprBuilder,
    original_vars: &[QuantVar],
    opened_vars: Vec<QuantVar>,
    original_ann: &QuantAnn,
    comparison: Expr,
) -> Expr {
    let mut ann = QuantAnn {
        mbqi: true,
        ..QuantAnn::default()
    };
    let mut outer_vars = original_vars.to_vec();
    let body = if opened_vars.is_empty() || original_ann.triggers.is_empty() {
        outer_vars.extend(opened_vars);
        comparison
    } else {
        builder.quant_with_ann(QuantOpKind::Forall, opened_vars, ann.clone(), comparison)
    };
    ann.triggers.clone_from(&original_ann.triggers);
    builder.quant_with_ann(QuantOpKind::Forall, outer_vars, ann, body)
}

/// Return `true` when the type or syntax guarantees `e < ∞`.
fn is_known_finite(expr: &Expr) -> bool {
    if let TyKind::UInt | TyKind::UReal = expr.ty.as_ref().unwrap() {
        return true;
    }
    match &expr.kind {
        ExprKind::Binary(bin_op, lhs, rhs) => match bin_op.node {
            BinOpKind::Add | BinOpKind::Mul | BinOpKind::Sup => {
                is_known_finite(lhs) && is_known_finite(rhs)
            }
            BinOpKind::Inf => is_known_finite(lhs) || is_known_finite(rhs),
            BinOpKind::Sub => is_known_finite(lhs),
            _ => false,
        },
        ExprKind::Unary(un_op, inner) => match un_op.node {
            UnOpKind::Iverson => true,
            UnOpKind::Parens => is_known_finite(inner),
            _ => false,
        },
        ExprKind::Cast(inner) => is_known_finite(inner),
        ExprKind::Lit(LitKind::UInt(_) | LitKind::Frac(_)) => true,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{
            FileId,
            util::{VariableCollector, remove_casts},
            visit::VisitorMut,
        },
        front::{
            parser::{parse_decls, parse_expr},
            resolve::Resolve,
            tycheck::Tycheck,
        },
        opt::RemoveParens,
        pretty::SimplePretty,
        resource_limits::LimitsRef,
        vc::subst::apply_subst,
    };

    fn assert_rewrites(direction: Direction, cases: &[(&str, &str)]) {
        for &(source, expected) in cases {
            let mut tcx = TyCtx::new(TyKind::EUReal);
            let mut expr = parse_expr(FileId::DUMMY, source).unwrap();
            let mut decls =
                parse_decls(FileId::DUMMY, "domain D { func f(arg: EUReal): EUReal }").unwrap();
            let mut resolve = Resolve::new(&mut tcx);
            resolve.visit_decls(&mut decls).unwrap();
            resolve.visit_expr(&mut expr).unwrap();
            Tycheck::new(&mut tcx).visit_expr(&mut expr).unwrap();

            let opened = Qelim::new(&mut tcx).rewrite_and_collect_opened_vars(&mut expr, direction);
            apply_subst(&tcx, &mut expr, &LimitsRef::new(None, None)).unwrap();
            for free in VariableCollector::from_expr(&expr).used_variables {
                assert!(
                    opened.iter().any(|var| var.name() == free),
                    "{free} escaped in {source}"
                );
            }

            RemoveParens.visit_expr(&mut expr).unwrap();
            let formula = remove_casts(&expr).pretty();
            assert_eq!(formula.pretty(usize::MAX).to_string(), expected, "{source}");
        }
    }

    #[test]
    fn lower_bound_rewrites() {
        #[rustfmt::skip]
        let cases = [
            ("inf x: EUReal. x", "x_0"),
            ("inf x: EUReal, y: EUReal. x + y", "(x_0 + y_0)"),
            ("sup x: EUReal. x",
             "ite(forall x: EUReal. (x <= upper_bound_0), upper_bound_0, ∞)"),
            ("sup x: Bool. sup y: Bool. [x == y]",
             "ite(forall x: Bool, y_0. ([(x == y_0)] <= upper_bound_0), upper_bound_0, ∞)"),
            ("sup x: Bool. inf y: Bool. [x == y]",
             "ite(forall x: Bool, lower_bound_0. \
                  (ite(forall y: Bool. ([(x == y)] >= lower_bound_0), lower_bound_0, 0) <= upper_bound_0), \
                  upper_bound_0, ∞)"),
            ("sup x: UInt @trigger(x + 1). sup y: EUReal. (x + 1) + y",
             "ite(forall x: UInt @trigger((x + 1)). forall y_0. (((x + 1) + y_0) <= upper_bound_0), \
                  upper_bound_0, ∞)"),

            ("(sup x: EUReal. x) → (inf y: EUReal. y)", "(x_0 → y_0)"),
            ("(sup x: EUReal. x) ↘ !(sup y: EUReal. y)", "(x_0 ↘ ! (y_0))"),
            ("(inf x: EUReal. x) ⊓ (inf y: EUReal. y)", "(x_0 ⊓ y_0)"),
            ("inf c: UReal. c * (inf x: EUReal. x)", "(c_0 * x_0)"),
            ("inf c: EUReal. c * (inf x: EUReal. x)", "(c_0 * inf x: EUReal. x)"),
            ("0 == (inf x: EUReal. x)", "(0 == inf x: EUReal. x)"),
            ("inf x: EUReal. f(x + (inf y: EUReal. y))", "f((x_0 + inf y: EUReal. y))"),

            ("(sup x: EUReal. x) <= (inf y: EUReal. y)", "(x_0 <= y_0)"),
            ("(inf x: EUReal. x) >= (sup y: EUReal. y)", "(x_0 >= y_0)"),
            ("(inf x: EUReal. x) < (sup y: EUReal. y)", "exists x_0, y_0. (x_0 < y_0)"),
            ("(sup x: EUReal. x) > (inf y: EUReal. y)", "exists x_0, y_0. (x_0 > y_0)"),

            ("ite(true, inf x: EUReal. x, 0)", "ite(true, x_0, 0)"),
            ("(inf a: EUReal. a) + ite((sup x: EUReal. x) <= 1, inf y: EUReal. y, 0)",
             "(a_0 + ite(forall x_0. (x_0 <= 1), y_0, 0))"),
            ("forall p: Bool. p && ((sup x: EUReal. x) <= 1 || (sup y: EUReal. y) > 0)",
             "forall p: Bool. forall x_0. (p && ((x_0 <= 1) || exists y_0. (y_0 > 0)))"),
            ("forall x: UInt @trigger(x + 1). (sup y: UInt. [x == y]) <= [x == 0]",
             "forall x: UInt @trigger((x + 1)). forall y_0. ([(x == y_0)] <= [(x == 0)])"),
        ];
        assert_rewrites(Direction::Down, &cases);
    }

    #[test]
    fn upper_bound_rewrites() {
        #[rustfmt::skip]
        let cases = [
            ("sup x: EUReal. x", "x_0"),
            ("inf x: EUReal. x",
             "ite(forall x: EUReal. (x >= lower_bound_0), lower_bound_0, 0)"),
            ("sup x: EUReal. inf y: EUReal. x + y",
             "ite(forall y: EUReal. ((x_0 + y) >= lower_bound_0), lower_bound_0, 0)"),

            ("(inf x: EUReal. x) ← (sup y: EUReal. y)", "(x_0 ← y_0)"),
            ("(inf x: EUReal. x) ↖ ~(inf y: EUReal. y)", "(x_0 ↖ ~ (y_0))"),
            ("(sup x: EUReal. x) ⊔ (sup y: EUReal. y)", "(x_0 ⊔ y_0)"),
            ("(sup x: EUReal. x) * [true]", "(x_0 * [true])"),

            ("(sup x: EUReal. x) <= (inf y: EUReal. y)", "forall x_0, y_0. (x_0 <= y_0)"),
            ("(inf x: EUReal. x) >= (sup y: EUReal. y)", "forall x_0, y_0. (x_0 >= y_0)"),
            ("(inf x: EUReal. x) < (sup y: EUReal. y)", "(x_0 < y_0)"),
            ("(sup x: EUReal. x) > (inf y: EUReal. y)", "(x_0 > y_0)"),

            ("ite((sup x: EUReal. x) <= 1, 0, sup y: EUReal. y)",
             "ite(forall x_0. (x_0 <= 1), 0, y_0)"),
            ("exists x: UInt @trigger(x + 1). (sup y: UInt. [x == y]) <= [x == 0]",
             "exists x: UInt @trigger((x + 1)). forall y_0. ([(x == y_0)] <= [(x == 0)])"),
        ];
        assert_rewrites(Direction::Up, &cases);
    }
}
