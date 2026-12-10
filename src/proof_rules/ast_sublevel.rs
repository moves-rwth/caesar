//! Almost-sure termination using Rule 3.2 of Majumdar and Sathiyanarayana (POPL 2025).
//!
//! `@ast_sublevel(I, V, U, r, p(r), M(r))` separates the nonnegative potential `V` from the rank `U: UInt`.
//! For every threshold `r`, the rank is bounded by `M(r)` on `I ∧ G ∧ V ≤ r`, and one iteration decreases the rank or exits with probability at least `p(r) > 0`.
//! Five generated procedures check these bounds, invariant preservation, and the expected potential.
//!
//! The potential check needs an upper expectation over the same demonic schedulers used by the lower invariant and progress checks.
//! We therefore check the original statements before any proof annotation can replace them, and require a loop-free body.
//! Once termination is established, the loop summary retains `I ∧ ¬G` and forgets modified variables.

use std::any::Any;

use crate::{
    ast::{
        BinOpKind, Block, DeclKind, DeclRef, Diagnostic, Direction, Expr, ExprBuilder, ExprKind,
        Files, Ident, ProcSpec, SourceFilePath, Span, Spanned, Stmt, StmtKind, Symbol, TyKind,
        UnOpKind, VarDecl, VarKind, util::VariableCollector, visit::VisitorMut,
    },
    front::{
        resolve::{Resolve, ResolveError},
        tycheck::{Tycheck, TycheckError},
    },
    intrinsic::annotations::{AnnotationDecl, AnnotationError, Calculus, tycheck_annotation_call},
    slicing::wrap_with_error_message,
    tyctx::TyCtx,
};

use super::{
    Encoding, EncodingEnvironment, GeneratedEncoding, ProcInfo,
    calculus::{ApproximationKind, CalculusType, FixpointKind},
    util::*,
};

#[derive(Debug)]
pub struct AstSublevelAnnotation(AnnotationDecl);

impl AstSublevelAnnotation {
    pub fn new(files: &mut Files) -> Self {
        let file = files
            .add(SourceFilePath::Builtin, "ast_sublevel".to_owned())
            .id;
        let name = Ident::with_dummy_file_span(Symbol::intern("ast_sublevel"), file);
        let inputs = [
            ("invariant", TyKind::Bool),
            ("potential", TyKind::UReal),
            ("rank", TyKind::UInt),
            ("threshold", TyKind::UReal),
            ("prob", TyKind::UReal),
            ("bound", TyKind::UReal),
        ]
        .into_iter()
        .map(|(name, ty)| intrinsic_param(file, name, ty, false))
        .collect();
        Self(AnnotationDecl {
            name,
            inputs: Spanned::with_dummy_file_span(inputs, file),
            span: Span::dummy_file_span(file),
        })
    }
}

impl Encoding for AstSublevelAnnotation {
    fn name(&self) -> Ident {
        self.0.name
    }

    fn resolve(
        &self,
        resolve: &mut Resolve<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), ResolveError> {
        let (outer, bound) = args.split_at_mut(args.len().min(3));
        resolve.visit_exprs(outer)?;
        resolve.with_subscope(|resolve| {
            let Some((threshold, functions)) = bound.split_first_mut() else {
                return Ok(());
            };
            let ExprKind::Var(name) = threshold.kind else {
                return Err(ResolveError::NotIdent(threshold.span));
            };
            resolve.declare(DeclKind::VarDecl(DeclRef::new(VarDecl {
                name,
                ty: TyKind::UReal,
                kind: VarKind::Mut,
                span: call_span,
                created_from: None,
            })))?;
            resolve.visit_exprs(functions)
        })
    }

    fn tycheck(
        &self,
        tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<(), TycheckError> {
        tycheck_annotation_call(tycheck, call_span, &self.0, args)
    }

    fn validate(
        &self,
        tcx: &TyCtx,
        call_span: Span,
        args: &[Expr],
        inner_stmt: &Stmt,
    ) -> Result<Vec<Diagnostic>, AnnotationError> {
        use super::source_checks::{SourceCheck::*, check_bound_variables, check_loop_source};
        let [_, _, _, threshold, prob, bound] = args else {
            unreachable!()
        };
        let diagnostics = check_loop_source(
            tcx,
            self.name(),
            call_span,
            inner_stmt,
            &[
                DemonicChoiceOnly,
                InitializedLocals,
                NoProcedureCalls,
                NoNestedLoops,
                NoProofStatements,
                NoRewardsOrWeights,
                SamplingIntrinsicsOnly,
            ],
        )?;
        check_bound_variables(
            call_span,
            inner_stmt,
            threshold,
            &[("prob", prob), ("bound", bound)],
        )?;
        Ok(diagnostics)
    }

    fn get_approximation(
        &self,
        fixpoint_kind: FixpointKind,
        inner_approximation_kind: ApproximationKind,
        calculus: Option<Calculus>,
    ) -> ApproximationKind {
        if calculus.is_some_and(|c| c.calculus_type != CalculusType::Wp) {
            return ApproximationKind::UNKNOWN;
        }
        match (fixpoint_kind, inner_approximation_kind) {
            (FixpointKind::Least, ApproximationKind::EXACT) => ApproximationKind::UNDER,
            _ => ApproximationKind::UNKNOWN,
        }
    }

    fn default_fixpoint_kind(&self, _direction: Direction, _args: &[Expr]) -> FixpointKind {
        FixpointKind::Least
    }

    fn transform(
        &self,
        tcx: &TyCtx,
        args: &[Expr],
        inner_stmt: &Stmt,
        env: EncodingEnvironment,
    ) -> Result<GeneratedEncoding, AnnotationError> {
        // a counterexample to the summary cannot refute a coproc before the certificate checks succeed.
        if env.direction != Direction::Down {
            return Err(AnnotationError::WrongProcedureDirection {
                span: env.call_span,
                annotation_name: self.name(),
                required: Direction::Down,
            });
        }

        let StmtKind::While(guard, body) = &inner_stmt.node else {
            return Err(AnnotationError::NotOnWhile {
                span: env.call_span,
                annotation_name: self.name(),
                annotated: Box::new(inner_stmt.clone()),
            });
        };
        let [invariant, potential, rank, threshold, prob, bound] = args else {
            unreachable!("typechecked annotation")
        };
        let ExprKind::Var(binder) = threshold.kind else {
            unreachable!("resolved threshold")
        };
        let mut variables = VariableCollector::from_stmt(inner_stmt);
        for expr in args {
            variables.add_expr(expr);
        }
        variables.declared_variables.insert(binder);
        let iteration = LoopIteration {
            tcx,
            span: env.call_span,
            body,
            modified: variables.free_modified().collect(),
            unchanged: variables.free_read_only().collect(),
        };

        // the threshold is a universally quantified input in each check that uses it.
        let builder = ExprBuilder::new(env.call_span);
        let r = tcx.clone_var(binder, env.call_span, VarKind::Input);
        let threshold = builder.var(r, tcx);
        let prob = builder.subst(prob.clone(), [(binder, threshold.clone())]);
        let bound = builder.subst(bound.clone(), [(binder, threshold.clone())]);
        let predicate = |op, lhs, rhs| builder.binary(op, Some(TyKind::Bool), lhs, rhs);
        let iverson = |expr| builder.unary(UnOpKind::Iverson, Some(TyKind::EUReal), expr);
        let active = predicate(BinOpKind::And, invariant.clone(), guard.clone());
        let sublevel = predicate(
            BinOpKind::And,
            active.clone(),
            predicate(BinOpKind::Le, potential.clone(), threshold),
        );
        let exit = builder.unary(UnOpKind::Not, Some(TyKind::Bool), guard.clone());

        let positive = predicate(
            BinOpKind::Lt,
            builder.zero_lit(&TyKind::UReal),
            prob.clone(),
        );
        let at_most_one = predicate(BinOpKind::Le, prob.clone(), builder.one_lit(&TyKind::UReal));
        let rank_bounded = predicate(
            BinOpKind::Le,
            builder.cast(TyKind::UReal, rank.clone()),
            bound,
        );
        let killed_potential = builder.ite(
            Some(TyKind::UReal),
            guard.clone(),
            potential.clone(),
            builder.zero_lit(&TyKind::UReal),
        );
        let decrease = predicate(BinOpKind::Lt, rank.clone(), iteration.initial(rank));

        let checks = [
            // I ⇒ 0 < p(r) ≤ 1
            iteration.state_check(
                "prob_conditions",
                r,
                invariant.clone(),
                predicate(BinOpKind::And, positive, at_most_one),
            ),
            // I ∧ G ∧ V ≤ r ⇒ U ≤ M(r)
            iteration.state_check("rank_bound", r, sublevel.clone(), rank_bounded),
            // I ∧ G ⇒ 1 ≤ wp[B]([I])
            iteration.body_check(
                "I_wp_subinvariant",
                Direction::Down,
                None,
                active.clone(),
                builder.one_lit(&TyKind::EUReal),
                iverson(invariant.clone()),
            ),
            // I ∧ G ⇒ awp[B](ite(G, V, 0)) ≤ V₀
            iteration.body_check(
                "V_awp_superinvariant",
                Direction::Up,
                None,
                active,
                builder.cast(TyKind::EUReal, iteration.initial(potential)),
                builder.cast(TyKind::EUReal, killed_potential),
            ),
            // I ∧ G ∧ V ≤ r ⇒ p(r) ≤ wp[B]([¬G ∨ U < U₀])
            iteration.body_check(
                "progress_condition",
                Direction::Down,
                Some(r),
                sublevel,
                builder.cast(TyKind::EUReal, prob),
                iverson(predicate(BinOpKind::Or, exit.clone(), decrease)),
            ),
        ];
        let decls = checks
            .into_iter()
            .map(|check| generate_proc(env.call_span, check, env.base_proc_ident, tcx))
            .collect();
        let exit_state = predicate(BinOpKind::And, invariant.clone(), exit);
        Ok(GeneratedEncoding {
            block: loop_summary(&env, invariant, exit_state, iteration.modified),
            decls: Some(decls),
            diagnostics: vec![],
        })
    }

    fn is_terminator(&self) -> bool {
        false
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

/// Assert the invariant at entry, forget modified variables, and retain the invariant and guard failure at exit.
fn loop_summary(
    env: &EncodingEnvironment,
    invariant: &Expr,
    exit_state: Expr,
    modified: Vec<Ident>,
) -> Block {
    let span = env.call_span;
    let builder = ExprBuilder::new(span);
    let embed = |expr| builder.unary(UnOpKind::Embed, Some(TyKind::EUReal), expr);
    let entry = Spanned::new(
        span,
        StmtKind::Assert(Direction::Down, embed(invariant.clone())),
    );
    Spanned::new(
        env.stmt_span,
        vec![
            wrap_with_error_message(entry, "loop-entry state might violate the invariant"),
            Spanned::new(span, StmtKind::Havoc(Direction::Down, modified)),
            Spanned::new(span, StmtKind::Assume(Direction::Down, embed(exit_state))),
        ],
    )
}

/// The program variables in scope across one iteration.
struct LoopIteration<'a> {
    tcx: &'a TyCtx,
    span: Span,
    body: &'a Block,
    modified: Vec<Ident>,
    unchanged: Vec<Ident>,
}

impl LoopIteration<'_> {
    fn initial(&self, expr: &Expr) -> Expr {
        to_init_expr(self.tcx, self.span, expr, &self.modified)
    }

    /// Check a Boolean implication in the current state without executing the body.
    fn state_check(&self, name: &str, threshold: Ident, pre: Expr, post: Expr) -> ProcInfo {
        let inputs = self
            .modified
            .iter()
            .chain(&self.unchanged)
            .copied()
            .chain([threshold])
            .collect();
        let builder = ExprBuilder::new(self.span);
        let embed = |expr| builder.unary(UnOpKind::Embed, Some(TyKind::EUReal), expr);
        ProcInfo {
            name: name.to_owned(),
            inputs: params_from_idents(inputs, self.tcx),
            outputs: vec![],
            spec: vec![
                ProcSpec::Requires(embed(pre)),
                ProcSpec::Ensures(embed(post)),
            ],
            body: Spanned::new(self.body.span, vec![]),
            direction: Direction::Down,
        }
    }

    /// Snapshot modified variables before executing the body under the lower or upper expectation.
    fn body_check(
        &self,
        name: &str,
        direction: Direction,
        threshold: Option<Ident>,
        active: Expr,
        pre: Expr,
        post: Expr,
    ) -> ProcInfo {
        let builder = ExprBuilder::new(self.span);
        let mut iteration = self.body.clone();
        let mut guard = builder.unary(UnOpKind::Embed, Some(TyKind::EUReal), self.initial(&active));
        if direction == Direction::Up {
            AwpEncoder.visit_block(&mut iteration).unwrap();
            guard = builder.unary(UnOpKind::Not, Some(TyKind::EUReal), guard);
        }
        let (mut inputs, mut statements) =
            encode_initial_state(self.tcx, self.span, &self.modified);
        inputs.extend(&self.unchanged);
        inputs.extend(threshold);
        statements.extend(iteration.node);
        ProcInfo {
            name: name.to_owned(),
            inputs: params_from_idents(inputs, self.tcx),
            outputs: params_from_idents(self.modified.clone(), self.tcx),
            spec: vec![
                ProcSpec::Requires(guard),
                ProcSpec::Requires(pre),
                ProcSpec::Ensures(post),
            ],
            body: Spanned::new(self.body.span, statements),
            direction,
        }
    }
}
