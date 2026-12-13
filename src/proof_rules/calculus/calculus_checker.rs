use std::collections::HashMap;

use crate::{
    ast::{DeclKind, DeclRef, Expr, ExprKind, Ident, ProcDecl, visit::VisitorMut},
    intrinsic::annotations::AnnotationUnsoundnessError,
    proof_rules::get_proc_calculus,
    tyctx::TyCtx,
};

use super::RecursiveProcBlame;

/// Check calculus compatibility across calls and the induction direction for recursion.
pub struct CalculusVisitor<'tcx> {
    tcx: &'tcx TyCtx,
    /// The set of recursive procedures along with the blame information for generating error messages
    recursive_procs: HashMap<Ident, RecursiveProcBlame>,
    calculus: Option<Ident>,
}

impl<'tcx> CalculusVisitor<'tcx> {
    pub fn new(tcx: &'tcx TyCtx, recursive_procs: HashMap<Ident, RecursiveProcBlame>) -> Self {
        CalculusVisitor {
            tcx,
            recursive_procs,
            calculus: None,
        }
    }
}

impl<'tcx> VisitorMut for CalculusVisitor<'tcx> {
    type Err = AnnotationUnsoundnessError;

    fn visit_expr(&mut self, e: &mut Expr) -> Result<(), Self::Err> {
        if let Some(context_calculus) = self.calculus
            && let ExprKind::Call(ident, _) = e.kind
            && let DeclKind::ProcDecl(proc) = self.tcx.get(ident).unwrap().as_ref()
            && let Some(call_calculus) = proc.borrow().calculus
            && context_calculus != call_calculus
        {
            return Err(AnnotationUnsoundnessError::CalculusCallMismatch {
                span: e.span,
                context_calculus,
                call_calculus,
            });
        }
        Ok(())
    }

    fn visit_proc(&mut self, proc_ref: &mut DeclRef<ProcDecl>) -> Result<(), Self::Err> {
        let proc = proc_ref.borrow();
        if let Some(calculus) = get_proc_calculus(&proc, self.tcx)
            && let Some(&blame) = self.recursive_procs.get(&proc.name)
            && calculus.calculus_type.fixpoint_kind().induction_direction() != proc.direction
        {
            return Err(AnnotationUnsoundnessError::UnsoundRecursion {
                direction: proc.direction,
                calculus_name: calculus.name,
                blame,
            });
        }

        self.calculus = proc.calculus;
        if let Some(body) = proc.body.borrow_mut().as_mut() {
            self.visit_block(body)?;
        }
        self.calculus = None;
        Ok(())
    }
}
