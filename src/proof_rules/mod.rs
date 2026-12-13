//! This module provides annotations that encode proof rules and their desugaring transformations.

pub mod calculus;

mod induction;
pub mod negations;
use induction::*;
mod unroll;
use unroll::*;
mod ast_sublevel;
mod mciver_ast;
mod source_checks;
use mciver_ast::*;
mod omega;
use omega::*;
mod ost;
use ost::*;
mod past;
use past::*;
mod util;
pub use util::*;

#[cfg(test)]
mod tests;

use std::{fmt, rc::Rc};

use crate::{
    ast::{
        Block, DeclKind, Diagnostic, Direction, Expr, ExprKind, Files, Ident, Param, ProcDecl,
        ProcSpec, Span, Stmt, StmtKind,
    },
    front::{
        resolve::{Resolve, ResolveError},
        tycheck::{Tycheck, TycheckError},
    },
    intrinsic::annotations::{
        AnnotationError, AnnotationKind, AnnotationUnsoundnessError, Calculus,
    },
    proof_rules::calculus::{
        ApproximationKind, ApproximationRecord, CalculusType, ProcSoundness, StmtKindName,
    },
    tyctx::TyCtx,
};

/// The necessary information for generating new procedure declarations e.g. during the transformation of an encoding annotation
pub struct ProcInfo {
    name: String,
    inputs: Vec<Param>,
    outputs: Vec<Param>,
    spec: Vec<ProcSpec>,
    body: Block,
    direction: Direction,
}

/// A loop replacement and the bound it supplies once its obligations hold.
/// The replacement and obligations are already in core HeyVL with respect to loop rules.
pub struct GeneratedEncoding {
    block: Block,
    approximation: ApproximationKind,
    obligations: Vec<DeclKind>,
    diagnostics: Vec<Diagnostic>,
}

impl GeneratedEncoding {
    fn inline(block: Block, direction: Direction) -> Self {
        Self {
            block,
            approximation: ApproximationKind::from_direction(direction),
            obligations: vec![],
            diagnostics: vec![],
        }
    }
}

/// The enclosing procedure determines the default semantics of its loop rules.
/// Negations inside the body do not change these defaults.
#[derive(Clone, Copy)]
pub struct ProcContext {
    direction: Direction,
    calculus: Option<CalculusType>,
}

impl ProcContext {
    pub fn new(direction: Direction, calculus: Option<Calculus>) -> Self {
        Self {
            direction,
            calculus: calculus.map(|c| c.calculus_type),
        }
    }

    fn induction_direction(&self) -> Direction {
        match self.calculus {
            Some(c) => c.fixpoint_kind().induction_direction(),
            None => self.direction,
        }
    }

    fn terminator(&self, span: Span, explicit: Option<&Expr>) -> Terminator {
        Terminator::resolve(self.calculus, self.direction, explicit, span)
    }
}

/// Context of one proof rule after its loop body has been encoded.
pub struct EncodingEnvironment {
    base_proc_ident: Ident,
    stmt_span: Span,
    call_span: Span,
    proc: ProcContext,
    body_approximation: ApproximationKind,
}

impl EncodingEnvironment {
    /// The termination and optional stopping rules need an exact body.
    /// Their premises can use the body in both directions.
    fn with_obligations(
        &self,
        direction: Direction,
        calculi: &[CalculusType],
        block: Block,
        obligations: Vec<DeclKind>,
    ) -> GeneratedEncoding {
        let compatible = self.proc.calculus.is_none_or(|c| calculi.contains(&c));
        let approximation = if compatible && self.body_approximation == ApproximationKind::EXACT {
            ApproximationKind::from_direction(direction)
        } else {
            ApproximationKind::UNKNOWN
        };
        GeneratedEncoding {
            block,
            approximation,
            obligations,
            diagnostics: vec![],
        }
    }
}

/// What VC generation needs to explain a loop in the source program.
pub enum LoopExplanation {
    /// Explain the body against its postexpectation and use the bound at loop entry.
    Invariant { entry_bound: Expr, body_post: Expr },
    /// Compute the finite unfoldings from the same cutoff as the encoding.
    Unroll { k: usize, cutoff: Vec<Stmt> },
}

/// The trait that all encoding annotations must implement
pub trait Encoding: fmt::Debug {
    fn name(&self) -> Ident;

    /// Resolve the arguments of the annotation call
    fn resolve(
        &self,
        resolve: &mut Resolve<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), ResolveError>;

    /// Typecheck the arguments of the annotation call.
    fn tycheck(
        &self,
        tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), TycheckError>;

    /// Validate the source statement before nested annotations are desugared.
    fn validate(
        &self,
        _tcx: &TyCtx,
        _call_span: Span,
        _args: &[Expr],
        _loop_stmt: WhileLoop<'_>,
    ) -> Result<Vec<Diagnostic>, AnnotationError> {
        Ok(vec![])
    }

    /// Replace the loop and report the bound justified by the generated code.
    fn transform(
        &self,
        tyctx: &TyCtx,
        args: &[Expr],
        loop_stmt: WhileLoop<'_>,
        enc_env: EncodingEnvironment,
    ) -> Result<GeneratedEncoding, AnnotationError>;

    /// Must the annotated loop be the final statement of its procedure?
    fn must_be_last(&self) -> bool {
        false
    }

    /// Describe the source-level calculation before nested loops are encoded.
    fn explain(
        &self,
        _tcx: &TyCtx,
        _args: &[Expr],
        _span: Span,
        _proc: ProcContext,
    ) -> Option<LoopExplanation> {
        None
    }
}

/// Initialize all intrinsic annotations by declaring them
pub fn init_encodings(files: &mut Files, tcx: &mut TyCtx) {
    let invariant = AnnotationKind::Encoding(Rc::new(InvariantAnnotation::new(tcx, files)));
    tcx.declare_global(DeclKind::AnnotationDecl(invariant));

    let k_ind = AnnotationKind::Encoding(Rc::new(KIndAnnotation::new(tcx, files)));
    tcx.declare_global(DeclKind::AnnotationDecl(k_ind));

    let bmc = AnnotationKind::Encoding(Rc::new(UnrollAnnotation::new(tcx, files)));
    tcx.declare_global(DeclKind::AnnotationDecl(bmc));

    let omega_inv = AnnotationKind::Encoding(Rc::new(OmegaInvAnnotation::new(tcx, files)));
    tcx.declare_global(DeclKind::AnnotationDecl(omega_inv));

    let ost = AnnotationKind::Encoding(Rc::new(OSTAnnotation::new(tcx, files)));
    tcx.declare_global(DeclKind::AnnotationDecl(ost));

    let past = AnnotationKind::Encoding(Rc::new(PASTAnnotation::new(tcx, files)));
    tcx.declare_global(DeclKind::AnnotationDecl(past));

    let ast = AnnotationKind::Encoding(Rc::new(ASTAnnotation::new(tcx, files)));
    tcx.declare_global(DeclKind::AnnotationDecl(ast));

    let sublevel =
        AnnotationKind::Encoding(Rc::new(ast_sublevel::AstSublevelAnnotation::new(files)));
    tcx.declare_global(DeclKind::AnnotationDecl(sublevel));
}

/// The obligations and approximation of one source body.
pub struct BodyEncoding {
    pub obligations: Vec<DeclKind>,
    pub diagnostics: Vec<Diagnostic>,
    pub soundness: ProcSoundness,
}

/// Encode nested loops bottom-up, collecting evidence only for source statements.
/// Generated code can duplicate the body or introduce auxiliary calls.
pub fn encode_body(
    tcx: &TyCtx,
    proc: Option<&ProcDecl>,
    body: &mut Block,
) -> Result<BodyEncoding, Diagnostic> {
    let calculus = proc.and_then(|p| get_proc_calculus(p, tcx));
    let direction = proc.map_or(Direction::Down, |p| p.direction);
    let mut encoder = BodyEncoder {
        tcx,
        proc: proc.map(|p| p.name),
        context: ProcContext::new(direction, calculus),
        obligations: vec![],
        diagnostics: vec![],
        approximations: vec![],
    };
    encoder.statements(&mut body.node, true)?;
    Ok(BodyEncoding {
        obligations: encoder.obligations,
        diagnostics: encoder.diagnostics,
        soundness: ProcSoundness::new(direction, encoder.approximations, calculus),
    })
}

struct BodyEncoder<'tcx> {
    tcx: &'tcx TyCtx,
    proc: Option<Ident>,
    context: ProcContext,
    obligations: Vec<DeclKind>,
    diagnostics: Vec<Diagnostic>,
    approximations: Vec<ApproximationRecord>,
}

impl BodyEncoder<'_> {
    fn statements(&mut self, stmts: &mut [Stmt], top_level: bool) -> Result<(), Diagnostic> {
        let len = stmts.len();
        for (i, stmt) in stmts.iter_mut().enumerate() {
            self.statement(stmt, top_level && i + 1 == len)?;
        }
        Ok(())
    }

    fn statement(&mut self, stmt: &mut Stmt, last_in_proc: bool) -> Result<(), Diagnostic> {
        match &mut stmt.node {
            StmtKind::Seq(stmts) => self.statements(stmts, false)?,
            StmtKind::If(_, a, b)
            | StmtKind::Demonic(a, b)
            | StmtKind::Angelic(a, b)
            | StmtKind::Additive(a, b) => {
                self.statements(&mut a.node, false)?;
                self.statements(&mut b.node, false)?;
            }
            StmtKind::While(_, body) => self.statements(&mut body.node, false)?,
            StmtKind::Annotation(span, name, args, inner) => {
                let decl = self.tcx.get(*name).unwrap();
                let DeclKind::AnnotationDecl(AnnotationKind::Encoding(rule)) = decl.as_ref() else {
                    return self.statement(inner, false);
                };
                let base_proc_ident = self.proc.ok_or_else(|| {
                    AnnotationError::NotInProcedure {
                        span: stmt.span,
                        annotation_name: *name,
                    }
                    .diagnostic()
                })?;
                let StmtKind::While(guard, body) = &mut inner.node else {
                    return Err(AnnotationError::NotOnWhile {
                        span: *span,
                        annotation_name: *name,
                        annotated: inner.clone(),
                    }
                    .diagnostic());
                };
                if rule.must_be_last() && !last_in_proc {
                    return Err(AnnotationUnsoundnessError::NotTerminator {
                        span: stmt.span,
                        enc_name: rule.name(),
                    }
                    .diagnostic());
                }

                // validate the original body before replacing any nested loops
                self.diagnostics.extend(
                    rule.validate(self.tcx, *span, args, WhileLoop { guard, body })
                        .map_err(AnnotationError::diagnostic)?,
                );
                let start = self.approximations.len();
                self.statements(&mut body.node, false)?;
                let body_approximation = ApproximationKind::infimum(&self.approximations[start..]);
                let env = EncodingEnvironment {
                    base_proc_ident,
                    stmt_span: stmt.span,
                    call_span: *span,
                    proc: self.context,
                    body_approximation,
                };
                let encoding = rule
                    .transform(self.tcx, args, WhileLoop { guard, body }, env)
                    .map_err(AnnotationError::diagnostic)?;
                self.approximations.push(ApproximationRecord {
                    span: stmt.span,
                    stmt_kind: StmtKindName::Loop,
                    kind: encoding.approximation & body_approximation,
                });
                self.obligations.extend(encoding.obligations);
                self.diagnostics.extend(encoding.diagnostics);
                stmt.span = encoding.block.span;
                stmt.node = StmtKind::Seq(encoding.block.node);
            }
            StmtKind::Assign(_, rhs) | StmtKind::Var(_, Some(rhs)) => {
                if let ExprKind::Call(callee, _) = rhs.kind
                    && let DeclKind::ProcDecl(proc) = self.tcx.get(callee).unwrap().as_ref()
                {
                    let direction = proc.borrow().direction;
                    self.approximations.push(ApproximationRecord {
                        span: rhs.span,
                        stmt_kind: StmtKindName::Call(direction),
                        kind: ApproximationKind::from_direction(direction),
                    });
                }
            }
            StmtKind::Negate(_) => self.approximations.push(ApproximationRecord {
                span: stmt.span,
                stmt_kind: StmtKindName::Stmt,
                kind: ApproximationKind::UNKNOWN,
            }),
            StmtKind::Var(_, None)
            | StmtKind::Havoc(..)
            | StmtKind::Assert(..)
            | StmtKind::Assume(..)
            | StmtKind::Compare(..)
            | StmtKind::Validate(..)
            | StmtKind::Tick(_)
            | StmtKind::Weigh(_)
            | StmtKind::Label(_) => {}
        }
        Ok(())
    }
}

/// Look up a procedure's calculus after name resolution.
pub fn get_proc_calculus(proc: &ProcDecl, tcx: &TyCtx) -> Option<Calculus> {
    let decl = tcx
        .get(proc.calculus?)
        .expect("resolved procedure annotation");
    let DeclKind::AnnotationDecl(AnnotationKind::Calculus(calculus)) = decl.as_ref() else {
        unreachable!("procedure annotations resolve to calculi")
    };
    Some(*calculus)
}
