//! Encode the proof for a lower/upper bound of an expectation of a loop using k-induction
//!
//! @k-induction takes the arguments:
//!
//! - `k`: the number of times the loop will be extended
//! - `invariant`: the invariant of the loop
//!
//! `@invariant` is a syntactic sugar for 1-induction and it is equivalent to `@k-induction(1, expr)`.

use std::fmt;

use crate::{
    ast::{
        Direction, Expr, Files, Ident, SourceFilePath, Span, Spanned, Stmt, StmtKind, Symbol,
        TyKind, visit::VisitorMut,
    },
    front::{
        resolve::{Resolve, ResolveError},
        tycheck::{Tycheck, TycheckError},
    },
    intrinsic::annotations::{AnnotationDecl, AnnotationError, tycheck_annotation_call},
    slicing::{wrap_with_error_message, wrap_with_success_message},
    tyctx::TyCtx,
};

use super::{
    Encoding, EncodingEnvironment, GeneratedEncoding, LoopExplanation, ProcContext, WhileLoop,
    util::{encode_iteration_post, encode_loop_spec, hey_const, intrinsic_param, loop_depth},
};

/// The "@induction" encoding is just syntactic sugar for 1-induction.
pub struct InvariantAnnotation(pub AnnotationDecl);

impl InvariantAnnotation {
    pub fn new(_tcx: &mut TyCtx, files: &mut Files) -> Self {
        let file = files
            .add(SourceFilePath::Builtin, "invariant".to_string())
            .id;
        // TODO: replace the dummy span with a proper span
        let name = Ident::with_dummy_file_span(Symbol::intern("invariant"), file);

        let invariant_param = intrinsic_param(file, "inv", TyKind::SpecTy, false);

        let anno_decl = AnnotationDecl {
            name,
            inputs: Spanned::with_dummy_file_span(vec![invariant_param], file),
            span: Span::dummy_file_span(file),
        };

        InvariantAnnotation(anno_decl)
    }
}

impl fmt::Debug for InvariantAnnotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("InvariantAnnotation")
            .field("annotation", &self.0)
            .finish()
    }
}

impl Encoding for InvariantAnnotation {
    fn name(&self) -> Ident {
        self.0.name
    }

    fn tycheck(
        &self,
        tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), TycheckError> {
        tycheck_annotation_call(tycheck, call_span, &self.0, args)?;
        Ok(())
    }

    fn resolve(
        &self,
        resolve: &mut Resolve<'_>,
        _call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), ResolveError> {
        resolve.visit_exprs(args)
    }

    fn transform(
        &self,
        tcx: &TyCtx,
        args: &[Expr],
        loop_stmt: WhileLoop<'_>,
        enc_env: EncodingEnvironment,
    ) -> Result<GeneratedEncoding, AnnotationError> {
        Ok(transform_k_induction(tcx, 1, &args[0], loop_stmt, enc_env))
    }

    fn explain(
        &self,
        _tcx: &TyCtx,
        args: &[Expr],
        _span: Span,
        _proc: ProcContext,
    ) -> Option<LoopExplanation> {
        let invariant = &args[0];
        Some(LoopExplanation::Invariant {
            entry_bound: invariant.clone(),
            body_post: invariant.clone(),
        })
    }
}

pub struct KIndAnnotation(AnnotationDecl);

impl KIndAnnotation {
    pub fn new(_tcx: &mut TyCtx, files: &mut Files) -> Self {
        let file = files
            .add(SourceFilePath::Builtin, "k_induction".to_string())
            .id;
        // TODO: replace the dummy span with a proper span
        let name = Ident::with_dummy_file_span(Symbol::intern("k_induction"), file);

        let k_param = intrinsic_param(file, "k", TyKind::UInt, true);
        let invariant_param = intrinsic_param(file, "inv", TyKind::SpecTy, false);

        let anno_decl = AnnotationDecl {
            name,
            inputs: Spanned::with_dummy_file_span(vec![k_param, invariant_param], file),
            span: Span::dummy_file_span(file),
        };

        KIndAnnotation(anno_decl)
    }
}

impl fmt::Debug for KIndAnnotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KIndAnnotation")
            .field("annotation", &self.0)
            .finish()
    }
}

impl Encoding for KIndAnnotation {
    fn name(&self) -> Ident {
        self.0.name
    }

    fn resolve(
        &self,
        resolve: &mut Resolve<'_>,
        _call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), ResolveError> {
        resolve.visit_exprs(args)
    }

    fn tycheck(
        &self,
        tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), TycheckError> {
        tycheck_annotation_call(tycheck, call_span, &self.0, args)?;
        if loop_depth(&args[0])? == 0 {
            return Err(TycheckError::InvalidArgument {
                span: args[0].span,
                message: "k must be greater than 0.",
            });
        }
        Ok(())
    }

    fn transform(
        &self,
        tcx: &TyCtx,
        args: &[Expr],
        loop_stmt: WhileLoop<'_>,
        enc_env: EncodingEnvironment,
    ) -> Result<GeneratedEncoding, AnnotationError> {
        let k = loop_depth(&args[0]).expect("typechecked induction depth");
        Ok(transform_k_induction(tcx, k, &args[1], loop_stmt, enc_env))
    }
}

/// Encode both Park induction (k = 1) and k-induction.
fn transform_k_induction(
    tcx: &TyCtx,
    k: usize,
    invariant: &Expr,
    loop_stmt: WhileLoop<'_>,
    enc_env: EncodingEnvironment,
) -> GeneratedEncoding {
    let annotation_span = enc_env.call_span;
    let direction = enc_env.proc.induction_direction();

    let havoc_vars = loop_stmt
        .variables()
        .modified_variables
        .into_iter()
        .collect();
    let mut buf = encode_induction_spec(annotation_span, invariant, havoc_vars, direction);

    // the messages about a single inductive step apply only to Park induction
    let mut next = if k == 1 {
        park_iteration_terminator(annotation_span, invariant, direction, tcx)
    } else {
        hey_const(annotation_span, invariant, direction, tcx).into()
    };

    // between iterations, check the invariant in the opposite direction
    for _ in 1..k {
        next = vec![
            Spanned::new(
                annotation_span,
                StmtKind::Assert(direction.toggle(), invariant.clone()),
            ),
            loop_stmt.iteration(enc_env.stmt_span, next),
        ];
    }
    buf.push(loop_stmt.iteration(enc_env.stmt_span, next));

    GeneratedEncoding::inline(Spanned::new(enc_env.stmt_span, buf), direction)
}

/// Encode the loop "spec call" with respective error messages.
fn encode_induction_spec(
    span: Span,
    invariant: &Expr,
    variables: Vec<Ident>,
    direction: Direction,
) -> Vec<Stmt> {
    let error_condition = match direction {
        Direction::Down => "pre ≰ I",
        Direction::Up => "pre ≱ I",
    };
    let error_msg = format!("pre might not entail the invariant ({error_condition})");
    let [assert, havoc, validate, assume] =
        encode_loop_spec(span, invariant, variables, invariant, direction);
    vec![
        wrap_with_error_message(assert, &error_msg),
        havoc,
        validate,
        wrap_with_success_message(assume, "invariant not necessary for inductivity"),
    ]
}

/// For Park induction only: HeyVL statements which always evaluate to `expr`, used as terminating statements in the loop iteration.
fn park_iteration_terminator(
    span: Span,
    expr: &Expr,
    direction: Direction,
    tcx: &TyCtx,
) -> Vec<Stmt> {
    let error_condition = match direction {
        Direction::Down => "I ≰ 𝚽(I)",
        Direction::Up => "I ≱ 𝚽(I)",
    };
    let error_msg = format!("invariant might not be inductive ({error_condition})");
    encode_iteration_post(span, expr, direction, tcx, &error_msg)
}
