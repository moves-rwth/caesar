//! Shared source-statement restrictions for termination proof rules.

use ariadne::ReportKind;

use crate::{
    ast::{
        DeclKind, Diagnostic, Direction, Expr, ExprKind, Ident, Label, Span, Stmt, StmtKind,
        TyKind,
        util::VariableCollector,
        visit::{VisitorMut, walk_expr, walk_stmt},
    },
    intrinsic::{annotations::AnnotationError, distributions::DistributionProc},
    tyctx::TyCtx,
};

/// Syntactic checks applied to a loop guard and its original body before desugaring.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SourceCheck {
    DemonicChoiceOnly,
    InitializedLocals,
    NoProcedureCalls,
    WarnInfiniteHavoc,
    NoNestedLoops,
    NoProofStatements,
    NoRewardsOrWeights,
    SamplingIntrinsicsOnly,
}

/// Visit the guard and body separately so the loop to which the annotation applies is exempt from `NoNestedLoops`.
pub fn check_loop_source(
    tcx: &TyCtx,
    annotation_name: Ident,
    call_span: Span,
    loop_stmt: &Stmt,
    checks: &[SourceCheck],
) -> Result<Vec<Diagnostic>, AnnotationError> {
    let StmtKind::While(guard, body) = &loop_stmt.node else {
        return Ok(vec![]);
    };
    let mut validator = SourceValidator {
        tcx,
        annotation_name,
        call_span,
        checks,
        diagnostics: vec![],
    };
    validator.visit_expr(&mut guard.clone())?;
    validator.visit_block(&mut body.clone())?;
    Ok(validator.diagnostics)
}

/// Certificate functions may depend on their bound argument and on unmodified program variables.
pub fn check_bound_variables(
    call_span: Span,
    loop_stmt: &Stmt,
    binder: &Expr,
    bounds: &[(&str, &Expr)],
) -> Result<(), AnnotationError> {
    if !matches!(loop_stmt.node, StmtKind::While(..)) {
        return Ok(());
    }
    let ExprKind::Var(binder) = binder.kind else {
        unreachable!("resolved annotation binder")
    };
    let variables = VariableCollector::from_stmt(loop_stmt);
    for &(name, bound) in bounds {
        for variable in VariableCollector::from_expr(bound).used_variables {
            if variable != binder && variables.modified_variables.contains(&variable) {
                return Err(AnnotationError::WrongArgument {
                    span: call_span,
                    arg: bound.clone(),
                    message: format!(
                        "`{name}` must not depend on loop-modified variable `{variable}`."
                    ),
                });
            }
        }
    }
    Ok(())
}

struct SourceValidator<'a> {
    tcx: &'a TyCtx,
    annotation_name: Ident,
    call_span: Span,
    checks: &'a [SourceCheck],
    diagnostics: Vec<Diagnostic>,
}

impl SourceValidator<'_> {
    fn unsupported(
        &self,
        statement_span: Span,
        message: &str,
        note: Option<&'static str>,
    ) -> AnnotationError {
        AnnotationError::UnsupportedStatement {
            span: self.call_span,
            annotation_name: self.annotation_name,
            statement_span,
            message: message.to_owned(),
            note,
        }
    }

    fn warn_infinite_havoc(&mut self, span: Span, variables: &[Ident]) {
        let labels: Vec<_> = variables
            .iter()
            .filter_map(|ident| {
                let ty = self.tcx.var_ty(*ident);
                (ty != TyKind::Bool).then(|| {
                    Label::new(span).with_message(format!(
                        "`{ident}` has type `{ty}`, which is not known to be finite."
                    ))
                })
            })
            .collect();
        if !labels.is_empty() {
            self.diagnostics.push(
                Diagnostic::new(ReportKind::Warning, span)
                    .with_message("Havoc domain may be infinite")
                    .with_labels(labels)
                    .with_note(format!(
                        "`@{}` requires finite nondeterminism.",
                        self.annotation_name
                    )),
            );
        }
    }
}

impl VisitorMut for SourceValidator<'_> {
    type Err = AnnotationError;

    fn visit_stmt(&mut self, stmt: &mut Stmt) -> Result<(), Self::Err> {
        use SourceCheck::*;
        let choice_note = Some("Only probabilistic or demonic choices are allowed.");
        let restriction = match &stmt.node {
            StmtKind::Angelic(..) => Some((
                DemonicChoiceOnly,
                "Angelic choice is not allowed.",
                choice_note,
            )),
            StmtKind::Additive(..) => Some((
                DemonicChoiceOnly,
                "Additive choice is not allowed.",
                choice_note,
            )),
            StmtKind::Havoc(Direction::Up, _) => Some((
                DemonicChoiceOnly,
                "Angelic havoc is not allowed.",
                choice_note,
            )),
            StmtKind::Havoc(Direction::Down, vars) => {
                if self.checks.contains(&WarnInfiniteHavoc) {
                    self.warn_infinite_havoc(stmt.span, vars);
                }
                None
            }
            StmtKind::Var(_, None) => Some((
                InitializedLocals,
                "Loop-local variables must be initialized.",
                Some("Use explicit `havoc` for demonic nondeterminism."),
            )),
            StmtKind::While(..) => Some((NoNestedLoops, "The loop body must be loop-free.", None)),
            StmtKind::Annotation(..) => Some((
                NoProofStatements,
                "Proof-rule annotations inside the loop body are not supported.",
                None,
            )),
            StmtKind::Assert(..)
            | StmtKind::Assume(..)
            | StmtKind::Compare(..)
            | StmtKind::Negate(..)
            | StmtKind::Validate(..) => {
                Some((NoProofStatements, "Proof commands are not allowed.", None))
            }
            StmtKind::Tick(..) | StmtKind::Weigh(..) => Some((
                NoRewardsOrWeights,
                "Rewards and weights are not allowed.",
                None,
            )),
            StmtKind::Seq(..)
            | StmtKind::Var(_, Some(_))
            | StmtKind::Assign(..)
            | StmtKind::Demonic(..)
            | StmtKind::If(..)
            | StmtKind::Label(_) => None,
        };
        if let Some((check, message, note)) = restriction
            && self.checks.contains(&check)
        {
            return Err(self.unsupported(stmt.span, message, note));
        }
        walk_stmt(self, stmt)
    }

    fn visit_expr(&mut self, expr: &mut Expr) -> Result<(), Self::Err> {
        if let ExprKind::Call(ident, _) = &expr.kind {
            match self.tcx.get(*ident).unwrap().as_ref() {
                DeclKind::ProcDecl(_) if self.checks.contains(&SourceCheck::NoProcedureCalls) => {
                    return Err(self.unsupported(
                        expr.span,
                        "Procedure calls are not allowed.",
                        None,
                    ));
                }
                DeclKind::ProcIntrin(intrinsic)
                    if self.checks.contains(&SourceCheck::SamplingIntrinsicsOnly)
                        && !intrinsic.clone().as_any_rc().is::<DistributionProc>() =>
                {
                    return Err(self.unsupported(
                        expr.span,
                        "Only probability-distribution procedure intrinsics are allowed.",
                        None,
                    ));
                }
                _ => {}
            }
        }
        walk_expr(self, expr)
    }
}
