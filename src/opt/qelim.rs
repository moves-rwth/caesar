//! HeyLo quantifier elimination.

use indexmap::IndexSet;
use tracing::debug;

use crate::{
    ast::{
        BinOpKind, DeclKind, DeclRef, Direction, Expr, ExprBuilder, ExprData, ExprKind, Ident,
        LitKind, QuantAnn, QuantOpKind, QuantVar, Span, SpanVariant, Spanned, Symbol, TyKind,
        UnOpKind, VarDecl, VarKind,
    },
    driver::quant_proof::QuantVcProveTask,
    tyctx::TyCtx,
};

pub struct Qelim<'tcx> {
    tcx: &'tcx mut TyCtx,
}

impl<'tcx> Qelim<'tcx> {
    pub fn new(tcx: &'tcx mut TyCtx) -> Self {
        Qelim { tcx }
    }

    pub fn qelim(&mut self, vc_expr: &mut QuantVcProveTask) {
        match vc_expr.direction {
            Direction::Down => self.qelim_inf(&mut vc_expr.expr),
            Direction::Up => self.qelim_sup(&mut vc_expr.expr),
        }
    }

    fn qelim_inf(&mut self, expr: &mut Expr) {
        if !matches!(expr.ty.as_ref().unwrap(), TyKind::Bool | TyKind::EUReal) {
            return;
        }
        let expr_data: &mut ExprData = &mut *expr;
        match &mut expr_data.kind {
            ExprKind::Var(_) => {}
            ExprKind::Call(_, _) => {}
            ExprKind::Ite(_, lhs, rhs) => {
                self.qelim_inf(lhs);
                self.qelim_inf(rhs);
            }
            ExprKind::Binary(bin_op, a, b) => match bin_op.node {
                BinOpKind::Add
                | BinOpKind::And
                | BinOpKind::Or
                | BinOpKind::Inf
                | BinOpKind::Sup => {
                    self.qelim_inf(a);
                    self.qelim_inf(b)
                }
                BinOpKind::Mul if is_finite(a) => self.qelim_inf(b),
                BinOpKind::Mul if is_finite(b) => self.qelim_inf(a),
                BinOpKind::Impl | BinOpKind::Compare => {
                    self.qelim_sup(a);
                    self.qelim_inf(b);
                }
                _ => {}
            },
            ExprKind::Unary(un_op, operand) => match un_op.node {
                UnOpKind::Not => self.qelim_sup(operand),
                UnOpKind::Parens => self.qelim_inf(operand),
                _ => {}
            },
            ExprKind::Cast(inner) => self.qelim_inf(inner),
            ExprKind::Quant(quant_op, quant_vars, ann, operand) => match quant_op.node {
                QuantOpKind::Inf | QuantOpKind::Forall => {
                    self.qelim_inf(operand);
                    *expr = self.elim_quant(expr_data.span, quant_vars, operand.clone());
                }
                QuantOpKind::Sup if expr_data.ty == Some(TyKind::EUReal) => {
                    *expr = self.elim_extremum(quant_op, quant_vars, ann, operand.clone());
                }
                _ => {}
            },
            ExprKind::Subst(..) => panic!("cannot handle subst"),
            ExprKind::Lit(_) => {}
        }
    }

    fn qelim_sup(&mut self, expr: &mut Expr) {
        if !matches!(expr.ty.as_ref().unwrap(), TyKind::Bool | TyKind::EUReal) {
            return;
        }
        let expr_data: &mut ExprData = &mut *expr;
        match &mut expr_data.kind {
            ExprKind::Var(_) => {}
            ExprKind::Call(_, _) => {}
            ExprKind::Ite(_, lhs, rhs) => {
                self.qelim_sup(lhs);
                self.qelim_sup(rhs);
            }
            ExprKind::Binary(bin_op, a, b) => match bin_op.node {
                BinOpKind::Add
                | BinOpKind::And
                | BinOpKind::Or
                | BinOpKind::Inf
                | BinOpKind::Sup => {
                    self.qelim_sup(a);
                    self.qelim_sup(b)
                }
                BinOpKind::Mul if is_finite(a) => self.qelim_sup(b),
                BinOpKind::Mul if is_finite(b) => self.qelim_sup(a),
                BinOpKind::CoImpl | BinOpKind::CoCompare => {
                    self.qelim_inf(a);
                    self.qelim_sup(b);
                }
                _ => {}
            },
            ExprKind::Unary(un_op, operand) => match un_op.node {
                UnOpKind::Non => self.qelim_inf(operand),
                UnOpKind::Parens => self.qelim_sup(operand),
                _ => {}
            },
            ExprKind::Cast(inner) => self.qelim_sup(inner),
            ExprKind::Quant(quant_op, quant_vars, ann, operand) => match quant_op.node {
                QuantOpKind::Sup | QuantOpKind::Exists => {
                    self.qelim_sup(operand);
                    *expr = self.elim_quant(expr_data.span, quant_vars, operand.clone());
                }
                QuantOpKind::Inf if expr_data.ty == Some(TyKind::EUReal) => {
                    *expr = self.elim_extremum(quant_op, quant_vars, ann, operand.clone());
                }
                _ => {}
            },
            ExprKind::Subst(..) => panic!("cannot handle subst"),
            ExprKind::Lit(_) => {}
        }
    }

    /// Express a supremum as the least upper bound and an infimum as the greatest lower bound in EUReal.
    ///
    /// ```text
    /// sup x. e = inf u. ite(forall x. e <= u, u, ∞)
    /// inf x. e = sup l. ite(forall x. e >= l, l, 0)
    /// ```
    ///
    /// The right-hand extrema are attained at these bounds, even when the original extrema are unattained.
    ///
    /// The current polarity lets us eliminate the outer quantifier and leave `u` or `l` free.
    /// A counterexample to `r <= sup x. e` then requires `u < r && (forall x. e <= u)`.
    /// A counterexample to `inf x. e <= r` then requires `r < l && (forall x. e >= l)`.
    fn elim_extremum(
        &self,
        quant_op: &Spanned<QuantOpKind>,
        quant_vars: &[QuantVar],
        ann: &QuantAnn,
        operand: Expr,
    ) -> Expr {
        let span = quant_op.span.variant(SpanVariant::Qelim);
        let builder = ExprBuilder::new(span);
        let (bound_name, comparison_op, fallback) = match quant_op.node {
            QuantOpKind::Sup => ("upper_bound", BinOpKind::Le, builder.infinity_lit()),
            QuantOpKind::Inf => (
                "lower_bound",
                BinOpKind::Ge,
                builder.bot_lit(&TyKind::EUReal),
            ),
            QuantOpKind::Forall | QuantOpKind::Exists => unreachable!(),
        };

        let name = self
            .tcx
            .fresh_ident(Ident::with_dummy_span(Symbol::intern(bound_name)), span);
        self.tcx.declare(DeclKind::VarDecl(DeclRef::new(VarDecl {
            name,
            ty: TyKind::EUReal,
            kind: VarKind::Quant,
            span,
            created_from: None,
        })));

        let bound = builder.var(name, self.tcx);
        let comparison = builder.binary(comparison_op, Some(TyKind::Bool), operand, bound.clone());
        let mut ann = ann.clone();
        // Keep the same instantiation policy as for the original extremum axioms.
        ann.mbqi = true;
        // The original variables remain local to the guard.
        let guard = Expr::new(ExprData {
            kind: ExprKind::Quant(
                Spanned::new(span, QuantOpKind::Forall),
                quant_vars.to_vec(),
                ann,
                comparison,
            ),
            ty: Some(TyKind::Bool),
            span,
        });
        builder.ite(Some(TyKind::EUReal), guard, bound, fallback)
    }

    fn elim_quant(&mut self, span: Span, quant_vars: &[QuantVar], operand: Expr) -> Expr {
        debug!(span=?span, quant_vars=?quant_vars, "eliminating quantifier");
        let span = span.variant(SpanVariant::Qelim);
        // havoc x, x binds x twice but needs only one substitution x -> x'
        let idents: IndexSet<Ident> = quant_vars
            .iter()
            .flat_map(|quant_var| match quant_var {
                QuantVar::Shadow(ident) => Some(*ident),
                QuantVar::Fresh(_) => None, // we do not need to eliminate fresh quantified variables, nice!
            })
            .collect();
        let builder = ExprBuilder::new(span);
        builder.subst_by(operand, idents, |ident| {
            let clone_var = self.tcx.clone_var(ident, span, VarKind::Quant);
            let fresh_ident = clone_var;
            builder.var(fresh_ident, self.tcx)
        })
    }
}

/// Simple heuristic to check whether an expression is always a finite number
/// (never equal to infty). May return false negatives.
fn is_finite(expr: &Expr) -> bool {
    if let TyKind::UInt | TyKind::UReal = expr.ty.as_ref().unwrap() {
        return true;
    }
    match &expr.kind {
        ExprKind::Binary(bin_op, lhs, rhs) => match bin_op.node {
            BinOpKind::Add | BinOpKind::Mul | BinOpKind::Sup => is_finite(lhs) && is_finite(rhs),
            BinOpKind::Inf => is_finite(lhs) || is_finite(rhs),
            BinOpKind::Sub => is_finite(lhs),
            _ => false,
        },
        ExprKind::Unary(un_op, inner) => match un_op.node {
            UnOpKind::Iverson => true,
            UnOpKind::Parens => is_finite(inner),
            _ => false,
        },
        ExprKind::Cast(inner) => is_finite(inner),
        ExprKind::Lit(LitKind::UInt(_) | LitKind::Frac(_)) => true,
        _ => false,
    }
}
