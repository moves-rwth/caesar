//! Encode the proof for refuting a lower/upper bound of an expectation of a loop by unrolling the loop k times
//!
//! @unroll takes the arguments:
//!
//! - `k`: the number of times the loop will be unrolled
//! - `terminator` (optional): the terminator of the loop, inferred from the calculus when omitted

use std::{any::Any, fmt};

use crate::{
    ast::{Expr, Files, Ident, SourceFilePath, Span, Spanned, Symbol, TyKind, visit::VisitorMut},
    front::{
        resolve::{Resolve, ResolveError},
        tycheck::{Tycheck, TycheckError},
    },
    intrinsic::annotations::{
        AnnotationDecl, AnnotationError, tycheck_annotation_call_with_optional_args,
    },
    slicing::wrap_with_error_message,
    tyctx::TyCtx,
};

use super::{
    Encoding, EncodingEnvironment, GeneratedEncoding, WhileLoop,
    util::{hey_const, intrinsic_param, loop_depth},
};

pub struct UnrollAnnotation(AnnotationDecl);

impl UnrollAnnotation {
    pub fn new(_tcx: &mut TyCtx, files: &mut Files) -> Self {
        let file = files.add(SourceFilePath::Builtin, "unroll".to_string()).id;

        // TODO: replace the dummy span with a proper span
        let name = Ident::with_dummy_file_span(Symbol::intern("unroll"), file);

        let k_param = intrinsic_param(file, "k", TyKind::UInt, true);
        let terminator_param = intrinsic_param(file, "terminator", TyKind::SpecTy, false);

        let anno_decl = AnnotationDecl {
            name,
            inputs: Spanned::with_dummy_file_span(vec![k_param, terminator_param], file),
            span: Span::dummy_file_span(file),
        };

        UnrollAnnotation(anno_decl)
    }
}

impl fmt::Debug for UnrollAnnotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnrollAnnotation")
            .field("annotation", &self.0)
            .finish()
    }
}

impl Encoding for UnrollAnnotation {
    fn name(&self) -> Ident {
        self.0.name
    }

    fn tycheck(
        &self,
        tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), TycheckError> {
        tycheck_annotation_call_with_optional_args(tycheck, call_span, &self.0, args, 1)?;
        loop_depth(&args[0])?;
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
        let k = loop_depth(&args[0]).expect("typechecked unrolling depth");
        let terminator = enc_env.terminator(args.get(1));

        let error_msg = format!("loop unrolling limit might be reached (k = {k})");
        // either polarity encodes the same constant, so match the procedure for slicing
        let [assert, assume] = hey_const(
            enc_env.call_span,
            &terminator.value,
            enc_env.proc_direction,
            tcx,
        );
        let terminator_stmts = vec![wrap_with_error_message(assert, &error_msg), assume];

        // extend the loop k times without intermediate assertions
        let buf = loop_stmt.unroll(enc_env.stmt_span, k, terminator_stmts);

        Ok(terminator.finish(self.name(), Spanned::new(enc_env.stmt_span, buf)))
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}
