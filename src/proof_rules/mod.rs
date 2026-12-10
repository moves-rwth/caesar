//! This module provides annotations that encode proof rules and their desugaring transformations.

pub mod calculus;

mod induction;
pub mod negations;
pub use induction::*;
mod unroll;
pub use unroll::*;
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

use std::{any::Any, fmt, rc::Rc};

use crate::{
    ast::{
        Block, DeclKind, DeclRef, Diagnostic, Direction, Expr, Files, Ident, Param, ProcDecl,
        ProcSpec, Span, Stmt, StmtKind,
        visit::{VisitorMut, walk_stmt},
    },
    driver::{front::SourceUnit, item::Item},
    front::{
        resolve::{Resolve, ResolveError},
        tycheck::{Tycheck, TycheckError},
    },
    intrinsic::annotations::{
        AnnotationError, AnnotationKind, AnnotationUnsoundnessError, Calculus,
    },
    proof_rules::calculus::{ApproximationKind, FixpointKind},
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

/// The result of transforming an annotation call.
/// It contains generated statements, declarations, and diagnostics.
pub struct GeneratedEncoding {
    block: Block,
    decls: Option<Vec<DeclKind>>,
    diagnostics: Vec<Diagnostic>,
}

/// The environment information when the encoding annotation is called
pub struct EncodingEnvironment {
    pub base_proc_ident: Ident,
    pub stmt_span: Span,
    pub call_span: Span,
    pub direction: Direction,
    pub calculus: Option<Calculus>,
}

/// Determine loop semantics from the calculus annotation, or infer them from the proof rule, direction, and arguments.
pub fn infer_fixpoint_kind(
    encoding: &dyn Encoding,
    calculus: Option<Calculus>,
    direction: Direction,
    args: &[Expr],
) -> FixpointKind {
    match calculus {
        Some(calculus) => calculus.calculus_type.fixpoint_kind(),
        None => encoding.default_fixpoint_kind(direction, args),
    }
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
        _inner_stmt: &Stmt,
    ) -> Result<Vec<Diagnostic>, AnnotationError> {
        Ok(vec![])
    }

    /// Transform the annotated loop into a sequence of statements and
    /// declarations.
    fn transform(
        &self,
        tyctx: &TyCtx,
        args: &[Expr],
        inner_stmt: &Stmt,
        enc_env: EncodingEnvironment,
    ) -> Result<GeneratedEncoding, AnnotationError>;

    /// Determine the approximation kind given the fixpoint semantics, inner
    /// approximation, and calculus. Rules that only make sense with a specific
    /// calculus (e.g. `@past` requires `@ert`) should return
    /// [ApproximationKind::UNKNOWN] when given an incompatible calculus.
    fn get_approximation(
        &self,
        fixpoint_kind: FixpointKind,
        inner_approximation_kind: ApproximationKind,
        calculus: Option<Calculus>,
    ) -> ApproximationKind;

    /// Infer the fixed-point kind from the direction and arguments when no calculus is annotated.
    fn default_fixpoint_kind(&self, direction: Direction, args: &[Expr]) -> FixpointKind;

    /// Indicates if the encoding annotation is required to be the last statement of a procedure.
    fn is_terminator(&self) -> bool;

    /// Return an [`Any`] reference for this encoding.
    fn as_any(&self) -> &dyn Any;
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

/// A struct to keep track of current procedure context when visiting the body of a procedure with a ['VisitorMut'].
pub struct ProcContext {
    pub name: Ident,
    pub direction: Direction,
    pub calculus: Option<Calculus>,
}
/// Walks the AST and transforms encoding annotations into their desugared form.
/// Correct and sound usage of the encoding annotations are also checked during this process.
pub struct EncodingVisitor<'tcx> {
    tcx: &'tcx mut TyCtx,
    new_source_units: Vec<Item<SourceUnit>>,
    diagnostics: Vec<Diagnostic>,
    terminator_annotation: Option<Ident>, // The name of the terminator annotation if there is one
    nesting_level: usize,
    proc_context: Option<ProcContext>, // The relevant context of the current procedure being visited for soundness
}

impl<'tcx> EncodingVisitor<'tcx> {
    pub fn new(tcx: &'tcx mut TyCtx) -> Self {
        EncodingVisitor {
            tcx,
            new_source_units: vec![],
            diagnostics: vec![],
            terminator_annotation: None,
            nesting_level: 0,
            proc_context: None,
        }
    }

    /// Finish this visitor, returning source units generated for side conditions and encoding diagnostics.
    pub fn finish(self) -> (Vec<Item<SourceUnit>>, Vec<Diagnostic>) {
        (self.new_source_units, self.diagnostics)
    }
}

/// Errors that can occur during the transformation of encoding annotations
/// AnnotationErrors are thrown when the usage of an annotation is incorrect (e.g. not on a while loop, not in a procedure, etc.)
/// UnsoundnessError are thrown when the usage of an annotation is unsound (e.g. mismatched calculus, not a terminator, etc.)
#[derive(Debug)]
pub enum EncodingVisitorError {
    Annotation(AnnotationError),
    Unsoundness(AnnotationUnsoundnessError),
}

impl EncodingVisitorError {
    pub fn diagnostic(self) -> Diagnostic {
        match self {
            EncodingVisitorError::Annotation(err) => err.diagnostic(),
            EncodingVisitorError::Unsoundness(err) => err.diagnostic(),
        }
    }
}

impl<'tcx> VisitorMut for EncodingVisitor<'tcx> {
    type Err = EncodingVisitorError;

    fn visit_proc(&mut self, proc_ref: &mut DeclRef<ProcDecl>) -> Result<(), Self::Err> {
        let proc_ref = proc_ref.clone(); // lose the reference to &mut self
        let proc = proc_ref.borrow();

        let curr_calculus =
            get_proc_calculus(&proc, self.tcx).map_err(EncodingVisitorError::Annotation)?;

        // Store the current procedure context
        self.proc_context = Some(ProcContext {
            name: proc.name,
            direction: proc.direction,
            calculus: curr_calculus,
        });

        let mut body = proc.body.borrow_mut();
        if let Some(block) = &mut *body {
            self.visit_block(block)?;
        }

        // Reset the context
        self.proc_context = None;

        Ok(())
    }

    fn visit_stmt(&mut self, s: &mut Stmt) -> Result<(), Self::Err> {
        match &mut s.node {
            // If the statement is an annotation, transform it
            StmtKind::Annotation(annotation_span, ident, inputs, inner_stmt) => {
                if let DeclKind::AnnotationDecl(AnnotationKind::Encoding(anno_ref)) =
                    self.tcx.get(*ident).unwrap().as_ref()
                {
                    self.diagnostics.extend(
                        anno_ref
                            .validate(self.tcx, *annotation_span, inputs, inner_stmt)
                            .map_err(EncodingVisitorError::Annotation)?,
                    );
                }

                // First visit the statement that is annotated and handle inner annotations
                self.nesting_level += 1;
                self.visit_stmt(inner_stmt)?;
                self.nesting_level -= 1;

                if let DeclKind::AnnotationDecl(AnnotationKind::Encoding(anno_ref)) =
                    self.tcx.get(*ident).unwrap().as_ref()
                {
                    // Try to get the current procedure context
                    let proc_context = self
                        .proc_context
                        .as_ref()
                        // If there is no procedure context, throw an error
                        .ok_or(EncodingVisitorError::Annotation(
                            AnnotationError::NotInProcedure {
                                span: s.span,
                                annotation_name: *ident,
                            },
                        ))?;

                    // Unpack the current procedure context
                    let direction = proc_context.direction;
                    let base_proc_ident = proc_context.name;
                    let annotation_span = *annotation_span;

                    // Check whether the calculus annotation is actually on a while loop (annotations can only be on while loops)
                    if let StmtKind::While(_, _) = inner_stmt.node {
                    } else {
                        return Err(EncodingVisitorError::Annotation(
                            AnnotationError::NotOnWhile {
                                span: annotation_span,
                                annotation_name: *ident,
                                annotated: Box::new(inner_stmt.as_ref().clone()),
                            },
                        ));
                    }

                    // A terminator annotation can't be nested in a block
                    if anno_ref.is_terminator() && self.nesting_level > 0 {
                        return Err(EncodingVisitorError::Unsoundness(
                            AnnotationUnsoundnessError::NotTerminator {
                                span: s.span,
                                enc_name: anno_ref.name(),
                            },
                        ));
                    }

                    let enc_env = EncodingEnvironment {
                        base_proc_ident,
                        stmt_span: s.span,
                        call_span: annotation_span, // TODO: if I change this to stmt_span, explain core vc works :(
                        direction,
                        calculus: proc_context.calculus,
                    };

                    // Generate new statements (and declarations) from the annotated loop
                    let mut enc_gen = anno_ref
                        .transform(self.tcx, inputs, inner_stmt, enc_env)
                        .map_err(EncodingVisitorError::Annotation)?;
                    self.diagnostics.append(&mut enc_gen.diagnostics);

                    // Visit generated statements
                    self.visit_block(&mut enc_gen.block)?;

                    // Replace the annotated loop with the generated statements
                    s.span = enc_gen.block.span;
                    s.node = StmtKind::Seq(enc_gen.block.node);

                    // Add the generated declarations to the list of source units of the compilation unit
                    if let Some(ref mut decls) = enc_gen.decls {
                        // Visit generated declarations
                        // Save the current context and reset it after visiting the declarations
                        let temp = self.proc_context.take();
                        self.visit_decls(decls)?;
                        self.proc_context = temp;

                        // Wrap generated declarations in items
                        let items: Vec<Item<SourceUnit>> = decls
                            .iter_mut()
                            .map(|decl| {
                                SourceUnit::from_generated_decl(
                                    decl.to_owned(),
                                    base_proc_ident.span,
                                )
                            })
                            .collect();

                        self.new_source_units.extend(items)
                    }

                    // Check if the annotation is a terminator annotation and set the flag
                    if anno_ref.is_terminator() {
                        self.terminator_annotation = Some(anno_ref.name());
                    }
                }
            }

            // If the statement is a block, increase the nesting level and walk the block
            StmtKind::If(_, _, _)
            | StmtKind::Angelic(_, _)
            | StmtKind::Demonic(_, _)
            | StmtKind::Additive(_, _)
            | StmtKind::Seq(_) => {
                if let Some(anno_name) = self.terminator_annotation {
                    return Err(EncodingVisitorError::Unsoundness(
                        AnnotationUnsoundnessError::NotTerminator {
                            span: s.span,
                            enc_name: anno_name,
                        },
                    ));
                } else {
                    self.nesting_level += 1;
                    walk_stmt(self, s)?;
                    self.nesting_level -= 1;
                }
            }
            _ => {
                // If there was a terminator annotation before, don't allow further statements
                if let Some(anno_name) = self.terminator_annotation {
                    return Err(EncodingVisitorError::Unsoundness(
                        AnnotationUnsoundnessError::NotTerminator {
                            span: s.span,
                            enc_name: anno_name,
                        },
                    ));
                } else {
                    walk_stmt(self, s)?
                }
            }
        }
        Ok(())
    }
}

/// Get the calculus from a procedure declaration if it exists.
///
/// Returns an error if the annotation is not valid.
pub fn get_proc_calculus(
    proc: &ProcDecl,
    tcx: &TyCtx,
) -> Result<Option<Calculus>, AnnotationError> {
    // If the procedure has a calculus annotation, try to extract it
    if let Some(ident) = proc.calculus.as_ref() {
        match tcx.get(*ident) {
            Some(decl) => {
                if let DeclKind::AnnotationDecl(AnnotationKind::Calculus(calculus)) = decl.as_ref()
                {
                    return Ok(Some(*calculus));
                }
            }
            None => {
                // If there isn't any calculus declaration that matches the annotation, throw an error
                return Err(AnnotationError::UnknownAnnotation {
                    span: proc.span,
                    annotation_name: *ident,
                });
            }
        }
    }
    Ok(None)
}
