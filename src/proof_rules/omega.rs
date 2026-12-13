//! Encode `@omega_invariant` for lower and upper bounds on loop expectations.
//!
//! The annotation binds a natural-number index in the invariant expression.
//! The optional terminator gives the body postexpectation at index zero.

use std::{any::Any, fmt};

use crate::{
    ast::{
        BinOpKind, DeclKind, DeclRef, Direction, Expr, ExprBuilder, ExprKind, Files, Ident,
        QuantOpKind, SourceFilePath, Span, Spanned, Stmt, Symbol, TyKind, VarDecl, VarKind,
        visit::VisitorMut,
    },
    front::{
        resolve::{Resolve, ResolveError},
        tycheck::{Tycheck, TycheckError},
    },
    intrinsic::annotations::{
        AnnotationDecl, AnnotationError, tycheck_annotation_call_with_optional_args,
    },
    slicing::{wrap_with_error_message, wrap_with_success_message},
    tyctx::TyCtx,
};

use super::{
    Encoding, EncodingEnvironment, GeneratedEncoding, WhileLoop,
    util::{encode_iteration_post, encode_loop_spec, intrinsic_param},
};

pub struct OmegaInvAnnotation(AnnotationDecl);

impl OmegaInvAnnotation {
    pub fn new(_tcx: &mut TyCtx, files: &mut Files) -> Self {
        let file = files
            .add(SourceFilePath::Builtin, "omega_invariant".to_string())
            .id;
        // TODO: replace the dummy span with a proper span
        let name = Ident::with_dummy_file_span(Symbol::intern("omega_invariant"), file);

        let index_param = intrinsic_param(file, "index", TyKind::UInt, false);
        let invariant_param = intrinsic_param(file, "invariant", TyKind::EUReal, false);
        let terminator_param = intrinsic_param(file, "terminator", TyKind::SpecTy, false);

        let anno_decl = AnnotationDecl {
            name,
            inputs: Spanned::with_dummy_file_span(
                vec![index_param, invariant_param, terminator_param],
                file,
            ),
            span: Span::dummy_file_span(file),
        };

        OmegaInvAnnotation(anno_decl)
    }
}

impl fmt::Debug for OmegaInvAnnotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OmegaInvAnnotation")
            .field("annotation", &self.0)
            .finish()
    }
}

impl Encoding for OmegaInvAnnotation {
    fn name(&self) -> Ident {
        self.0.name
    }

    fn resolve(
        &self,
        resolve: &mut Resolve<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), ResolveError> {
        // Scope the index to the invariant expression.
        let (invariant_args, terminator_args) = args.split_at_mut(args.len().min(2));
        resolve.with_subscope(|resolve| {
            let mut args_iter = invariant_args.iter_mut();
            if let Some(index) = args_iter.next() {
                if let ExprKind::Var(var_ref) = &index.kind {
                    let var_decl = VarDecl {
                        name: *var_ref,
                        ty: TyKind::UInt,
                        kind: VarKind::Mut,
                        span: call_span,
                        created_from: None,
                    };
                    resolve.declare(DeclKind::VarDecl(DeclRef::new(var_decl)))?;
                } else {
                    return Err(ResolveError::NotIdent(index.span));
                }
            }
            resolve.visit_exprs(args_iter.into_slice())
        })?;
        resolve.visit_exprs(terminator_args)
    }

    fn tycheck(
        &self,
        tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), TycheckError> {
        tycheck_annotation_call_with_optional_args(tycheck, call_span, &self.0, args, 2)
    }

    fn transform(
        &self,
        tcx: &TyCtx,
        args: &[Expr],
        loop_stmt: WhileLoop<'_>,
        enc_env: EncodingEnvironment,
    ) -> Result<GeneratedEncoding, AnnotationError> {
        let span = enc_env.call_span;
        let ExprKind::Var(index) = &args[0].kind else {
            unreachable!("error should have been caught during resolve")
        };
        let index = *index;
        let invariant = &args[1];
        let terminator = enc_env.terminator(args.get(2));
        let direction = terminator.direction();
        let mut stmts = encode_omega_spec(span, direction, loop_stmt, index, invariant);
        let body_post = omega_body_post(tcx, span, index, invariant, terminator.value.clone());
        let relation = direction.map("≰", "≱");
        let inductivity_message =
            format!("ω-invariant might not be inductive (I({index}) {relation} 𝚽(I({index} - 1)))");
        let post = encode_iteration_post(span, &body_post, direction, tcx, &inductivity_message);
        stmts.push(loop_stmt.iteration(enc_env.stmt_span, post));

        Ok(terminator.finish(self.name(), Spanned::new(span, stmts)))
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

/// Assert the supremum or infimum at loop entry and check the invariant at an arbitrary index.
fn encode_omega_spec(
    span: Span,
    direction: Direction,
    loop_stmt: WhileLoop<'_>,
    index: Ident,
    invariant: &Expr,
) -> Vec<Stmt> {
    let quantifier = direction.map(QuantOpKind::Sup, QuantOpKind::Inf);
    let bound = ExprBuilder::new(span).quant(quantifier, [index], invariant.clone());
    let variables = loop_stmt
        .variables()
        .free_modified()
        .chain([index])
        .collect();
    let [assert, havoc, validate, assume] =
        encode_loop_spec(span, &bound, variables, invariant, direction);
    let relation = direction.map("≰", "≱");
    let entry_message = format!(
        "pre might not entail the loop-entry bound (pre {relation} {} {index}. I({index}))",
        quantifier.as_str()
    );
    vec![
        wrap_with_error_message(assert, &entry_message),
        havoc,
        validate,
        wrap_with_success_message(assume, "ω-invariant not necessary for inductivity"),
    ]
}

/// The body postexpectation is I(n - 1), with I(-1) equal to the terminator.
fn omega_body_post(
    tcx: &TyCtx,
    span: Span,
    index: Ident,
    invariant: &Expr,
    terminator: Expr,
) -> Expr {
    let builder = ExprBuilder::new(span);
    let n = builder.var(index, tcx);
    let is_zero = builder.eq(n.clone(), builder.uint(0));
    let previous_index = builder.binary(BinOpKind::Sub, Some(TyKind::UInt), n, builder.uint(1));
    let previous_invariant = builder.subst(invariant.clone(), [(index, previous_index)]);
    builder.ite(
        invariant.ty.clone(),
        is_zero,
        terminator,
        previous_invariant,
    )
}
