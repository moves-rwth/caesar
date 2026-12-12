//! Translation of HeyVL expressions to Z3 terms and their defining formulas.

use indexmap::IndexMap;
use itertools::Itertools;
use ref_cast::RefCast;
use std::{borrow::Cow, cell::OnceCell, collections::HashMap};
use z3::{
    Pattern,
    ast::{Ast, Bool, Dynamic, Int, Real},
};

use crate::{
    ast::{
        BinOpKind, DeclKind, Expr, ExprData, ExprKind, Ident, LitKind, QuantAnn, QuantOp,
        QuantOpKind, QuantVar, Trigger, TyKind, UnOpKind,
    },
    pretty::pretty_string,
    smt::funcs::fuel::literals::LiteralExprSet,
    util::{RefEqShared, Shared},
};

use super::{
    SmtCtx, contains_ite,
    symbolic::{ScopeSymbolic, Symbolic, SymbolicPair},
};
use z3rro::{
    List, LitWrap, SmtBranch, SmtEq, UInt, UReal,
    eureal::EUReal,
    orders::{
        SmtCompleteLattice, SmtGodel, SmtLattice, SmtOrdering, SmtPartialOrd, smt_bool_embed,
        smt_max, smt_min,
    },
    quantifiers::{QuantifierMeta, QuantifierType},
    scope::{SmtBinder, SmtScope},
};

/// Maps declared HeyVL names to SMT values and tracks SMT-only variables such as fuel.
///
/// For a parameter `n: UInt` bound to `k: Int` and fuel `f`, [`Self::lookup`] maps `n` to `k` and [`Self::smt_scope`] binds `k, f` with `k ≥ 0`.
#[derive(Clone, Default)]
pub struct VariableBindings<'ctx> {
    /// Bindings in declaration order, initialized by the caller or on first lookup.
    by_ident: IndexMap<Ident, OnceCell<ScopeSymbolic<'ctx>>>,
    /// SMT variables with no corresponding HeyVL identifier, together with their type constraints.
    pub auxiliary_scope: SmtScope<'ctx>,
}

impl<'ctx> VariableBindings<'ctx> {
    /// Declare the names of a binder without creating SMT constants.
    fn declare(names: impl IntoIterator<Item = Ident>) -> Self {
        Self {
            by_ident: names
                .into_iter()
                .map(|name| (name, OnceCell::new()))
                .collect(),
            auxiliary_scope: SmtScope::new(),
        }
    }

    /// Bind a name to an existing SMT value and its type constraints.
    pub fn bind(&mut self, name: Ident, value: ScopeSymbolic<'ctx>) {
        self.by_ident.insert(name, OnceCell::from(value));
    }

    /// Return the SMT value for a declared name, allocating the value on first use.
    /// If `name` is absent from these bindings, return `None` without inserting an entry.
    pub fn lookup(&self, ctx: &SmtCtx<'ctx>, name: Ident) -> Option<&Symbolic<'ctx>> {
        let slot = self.by_ident.get(&name)?;
        let value = slot.get_or_init(|| ScopeSymbolic::fresh_variable(ctx, name));
        Some(&value.symbolic)
    }

    /// Iterate over the HeyVL names in their order of introduction.
    pub fn idents(&self) -> impl Iterator<Item = Ident> + '_ {
        self.by_ident.keys().copied()
    }

    /// Yield the SMT scope of each HeyVL identifier in declaration order, then the auxiliary scope.
    fn scopes<'a>(&'a self, ctx: &'a SmtCtx<'ctx>) -> impl Iterator<Item = &'a SmtScope<'ctx>> {
        let named = self.by_ident.iter().map(move |(&name, slot)| {
            let value = slot.get_or_init(|| ScopeSymbolic::fresh_variable(ctx, name));
            &value.scope
        });
        named.chain(std::iter::once(&self.auxiliary_scope))
    }

    /// Collect the SMT variables and constraints for every HeyVL binding and every SMT-only variable.
    /// This initializes any HeyVL bindings whose values have yet to be allocated.
    pub fn smt_scope(&self, ctx: &SmtCtx<'ctx>) -> SmtScope<'ctx> {
        let mut scope = SmtScope::new();
        scope.extend(self.scopes(ctx));
        scope
    }

    /// Type constraints for the SMT variables allocated so far.
    fn constraints(&self) -> impl Iterator<Item = &Bool<'ctx>> {
        self.by_ident
            .values()
            .filter_map(OnceCell::get)
            .flat_map(|value| value.scope.constraints())
            .chain(self.auxiliary_scope.constraints())
    }
}

#[derive(Default)]
struct ScopeFrame<'smt, 'ctx> {
    cache: TranslateCache<'ctx>,
    bindings: Cow<'smt, VariableBindings<'ctx>>,
    locals: SmtScope<'ctx>,
}

/// A stack of binders with a shared set of free-variable bindings.
/// In `forall x: UInt. exists y: UInt. x + y == u`, the inner binder supplies `y`, the outer binder supplies `x`, and the free-variable bindings supply `u`.
#[derive(Default)]
struct ScopeStack<'smt, 'ctx> {
    /// Each free name denotes the same SMT value throughout this translation.
    free: VariableBindings<'ctx>,
    current: ScopeFrame<'smt, 'ctx>,
    parents: Vec<ScopeFrame<'smt, 'ctx>>,
}

impl<'smt, 'ctx> ScopeStack<'smt, 'ctx> {
    fn with_bindings(bindings: &'smt VariableBindings<'ctx>) -> Self {
        Self {
            current: ScopeFrame {
                bindings: Cow::Borrowed(bindings),
                ..Default::default()
            },
            ..Default::default()
        }
    }

    fn frames(&self) -> impl DoubleEndedIterator<Item = &ScopeFrame<'smt, 'ctx>> {
        self.parents.iter().chain(std::iter::once(&self.current))
    }

    fn free_variables(&self) -> &VariableBindings<'ctx> {
        &self.free
    }

    /// Return the scope that owns fresh SMT variables introduced under the current bindings.
    fn current_scope_mut(&mut self) -> &mut SmtScope<'ctx> {
        &mut self.current.locals
    }

    fn enter_quantifier(&mut self, names: impl IntoIterator<Item = Ident>) {
        let frame = ScopeFrame {
            bindings: Cow::Owned(VariableBindings::declare(names)),
            ..Default::default()
        };
        self.parents
            .push(std::mem::replace(&mut self.current, frame));
    }

    fn leave_quantifier(&mut self) -> ScopeFrame<'smt, 'ctx> {
        let parent = self
            .parents
            .pop()
            .expect("expected an open HeyVL quantifier");
        std::mem::replace(&mut self.current, parent)
    }

    fn clear_caches(&mut self) {
        self.current.cache.clear();
        for parent in &mut self.parents {
            parent.cache.clear();
        }
    }

    /// Search the binders from innermost to outermost.
    /// If none declares `name`, reuse or create its entry in `free`.
    fn variable(&mut self, ctx: &SmtCtx<'ctx>, name: Ident) -> Symbolic<'ctx> {
        if let Some(value) = self
            .frames()
            .rev()
            .find_map(|binder| binder.bindings.lookup(ctx, name))
        {
            return value.clone();
        }
        if let Some(value) = self.free.lookup(ctx, name) {
            return value.clone();
        }

        let fresh = ScopeSymbolic::fresh_variable(ctx, name);
        let value = fresh.symbolic.clone();
        self.free.bind(name, fresh);
        value
    }

    fn constraints(&self) -> impl Iterator<Item = &Bool<'ctx>> {
        self.free
            .constraints()
            .chain(self.frames().flat_map(|binder| {
                binder
                    .bindings
                    .constraints()
                    .chain(binder.locals.constraints())
            }))
    }
}

/// An SMT term together with the local variables and constraints it depends on.
///
/// For `1 + (inf x: EUReal. p + x) > p` with free input `p: EUReal`, a fresh `v` represents the greatest lower bound.
/// ```text
/// term               = 1 + v > p
/// locals.bounds      = [v: EUReal]
/// locals.constraints = [∀ x. v ≤ p + x,
///                       ∀ b. (∀ x. b ≤ p + x) ⇒ b ≤ v]
/// ```
#[must_use]
pub struct TranslatedExpr<'ctx, T> {
    /// The value of the expression under the supplied variable bindings.
    pub term: T,
    /// Bind these variables and their defining constraints around the formula that consumes `term`.
    pub locals: SmtScope<'ctx>,
}

impl<'ctx> TranslatedExpr<'ctx, Bool<'ctx>> {
    /// Universally close `term` as `∀ locals.bounds. (⋀ locals.constraints) ⇒ term`.
    ///
    /// For `term = (v > n)` and a local `v` defined by `v = n + 1`, this gives `∀ v. (v = n + 1) ⇒ (v > n)`.
    pub fn forall_locals(self) -> Bool<'ctx> {
        self.locals
            .forall(&QuantifierMeta::local_definitions(), &self.term)
    }

    /// Existentially close `term` as `∃ locals.bounds. (⋀ locals.constraints) ∧ term`.
    ///
    /// For `term = (v > n)` and a local `v` defined by `v = n + 1`, this gives `∃ v. (v = n + 1) ∧ (v > n)`.
    pub fn exists_locals(self) -> Bool<'ctx> {
        self.locals
            .exists(&QuantifierMeta::local_definitions(), &self.term)
    }
}

/// Errors encountered while encoding a resolved, type-checked HeyVL expression in SMT.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub enum TranslationError {
    /// The caller supplied a scope that omits a free variable of the expression being encoded.
    #[error(
        "the encoder did not bind the resolved HeyVL variable `{0}` in this scope (internal translation error)"
    )]
    UnboundVariable(Ident),
}

/// Translate under `bindings`, returning the term with its own local scope or reporting the first unbound HeyVL name.
pub fn translate_in<'ctx, T>(
    ctx: &SmtCtx<'ctx>,
    bindings: &VariableBindings<'ctx>,
    f: impl FnOnce(&mut TranslateExprs<'_, 'ctx>) -> TranslatedExpr<'ctx, T>,
) -> Result<TranslatedExpr<'ctx, T>, TranslationError> {
    translate_in_with_literals(ctx, bindings, &LiteralExprSet::default(), f)
}

/// Translate under the same bindings while marking the selected subexpressions as literals.
pub fn translate_in_with_literals<'ctx, T>(
    ctx: &SmtCtx<'ctx>,
    bindings: &VariableBindings<'ctx>,
    literals: &LiteralExprSet,
    f: impl FnOnce(&mut TranslateExprs<'_, 'ctx>) -> TranslatedExpr<'ctx, T>,
) -> Result<TranslatedExpr<'ctx, T>, TranslationError> {
    let mut translate = TranslateExprs {
        scope: ScopeStack::with_bindings(bindings),
        literal_exprs: Cow::Borrowed(literals),
        ..TranslateExprs::new(ctx)
    };

    let result = f(&mut translate);
    if let Some(name) = translate.free_variables().idents().next() {
        return Err(TranslationError::UnboundVariable(name));
    }

    Ok(result)
}

/// Translates HeyVL expressions in a shared formula scope.
pub struct TranslateExprs<'smt, 'ctx> {
    /// SMT sorts and function declarations used to interpret the formula.
    pub ctx: &'smt SmtCtx<'ctx>,
    /// Resolves each HeyVL name at its occurrence in the formula.
    scope: ScopeStack<'smt, 'ctx>,
    /// Subexpressions marked as literals for this traversal.
    literal_exprs: Cow<'smt, LiteralExprSet>,
}

impl<'smt, 'ctx> TranslateExprs<'smt, 'ctx> {
    pub fn new(ctx: &'smt SmtCtx<'ctx>) -> Self {
        TranslateExprs {
            ctx,
            scope: ScopeStack::default(),
            literal_exprs: Cow::Owned(LiteralExprSet::default()),
        }
    }

    /// The free variables allocated while translating these expressions.
    pub fn free_variables(&self) -> &VariableBindings<'ctx> {
        self.scope.free_variables()
    }

    /// Constraints on free inputs and bindings in the currently open scopes.
    /// Assert these in the solver alongside the formula obtained from [`Self::translate_bool`].
    pub fn assumptions(&self) -> impl Iterator<Item = &Bool<'ctx>> {
        self.scope.constraints()
    }

    /// Enter a HeyVL quantifier's lexical scope without allocating SMT constants.
    pub fn enter_quantifier(&mut self, vars: impl IntoIterator<Item = Ident>) {
        self.scope.enter_quantifier(vars);
    }

    /// Restore the enclosing bindings and their translation cache.
    pub fn leave_quantifier(&mut self) {
        self.scope.leave_quantifier();
    }

    /// Return the completed binder and restore its parent after translating the triggers.
    /// In `∀ p. P(inf x. E(p,x))`, finishing `x` makes `p`'s scope current for the infimum result.
    fn finish_quantifier(&mut self, op: &QuantOp, ann: &QuantAnn) -> SmtBinder<'ctx> {
        let mut meta = QuantifierMeta::new(format!("span{:?}", op.span));
        meta.set_patterns(self.t_triggers(&ann.triggers));
        meta.mbqi = ann.mbqi;
        let frame = self.scope.leave_quantifier();
        SmtBinder {
            variables: frame.bindings.smt_scope(self.ctx),
            locals: frame.locals,
            meta,
        }
    }

    /// Translate a Boolean expression and return the local bindings needed by its formula.
    pub fn translate_bool(&mut self, expr: &Expr) -> TranslatedExpr<'ctx, Bool<'ctx>> {
        self.with_local_scope(|t| t.t_bool(expr))
    }

    /// Translate an expression of any supported type and return the local bindings needed by its term.
    pub fn translate_symbolic(&mut self, expr: &Expr) -> TranslatedExpr<'ctx, Symbolic<'ctx>> {
        self.with_local_scope(|t| t.t_symbolic(expr))
    }

    /// Look up a HeyVL variable, allocating its SMT value on first use.
    pub fn variable(&mut self, name: Ident) -> Symbolic<'ctx> {
        self.scope.variable(self.ctx, name)
    }

    /// Collect the locals introduced by `f` in a fresh frame that shares the surrounding HeyVL bindings.
    fn with_local_scope<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> TranslatedExpr<'ctx, T> {
        self.enter_quantifier([]);
        let term = f(self);
        let frame = self.scope.leave_quantifier();
        TranslatedExpr {
            term,
            locals: frame.locals,
        }
    }

    /// Defines what expressions should be considered literal from now. Literal
    /// expressions are marked during translation by wrapping them in
    /// `Lit`-functions. An expression is literal if it always has the same
    /// value under all interpretations. Quantifier instantiation using Lit
    /// values does not consume fuel.
    ///
    /// See [crate::smt::funcs::fuel]
    pub fn set_literal_exprs(&mut self, literal_exprs: LiteralExprSet) {
        self.literal_exprs = Cow::Owned(literal_exprs);
        self.scope.clear_caches();
    }

    fn cache(&mut self) -> &mut TranslateCache<'ctx> {
        &mut self.scope.current.cache
    }

    fn wrap_if_literal<A: LitWrap<'ctx>>(&self, expr: &Expr, ast: A) -> A {
        if self.literal_exprs.is_literal(expr) {
            ast.lit_wrap(self.ctx)
        } else {
            ast
        }
    }

    fn t_symbolic(&mut self, expr: &Expr) -> Symbolic<'ctx> {
        match &expr.ty.as_ref().unwrap() {
            TyKind::Bool => Symbolic::Bool(self.t_bool(expr)),
            TyKind::Int => Symbolic::Int(self.t_int(expr)),
            TyKind::UInt => Symbolic::UInt(self.t_uint(expr)),
            TyKind::Real => Symbolic::Real(self.t_real(expr)),
            TyKind::UReal => Symbolic::UReal(self.t_ureal(expr)),
            TyKind::EUReal => Symbolic::EUReal(self.t_eureal(expr)),
            TyKind::Tuple(_) => todo!(),
            TyKind::List(_) => Symbolic::List(self.t_list(expr)),
            TyKind::Domain(_) => Symbolic::Uninterpreted(self.t_uninterpreted(expr)),
            TyKind::String => unreachable!(),
            TyKind::SpecTy => unreachable!(),
            TyKind::Unresolved(_) => unreachable!(),
            TyKind::None => unreachable!(),
        }
    }

    fn t_bool(&mut self, expr: &Expr) -> Bool<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::Bool),
            "expr is not of type Bool: {expr:?}"
        );

        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache().get(expr)
        {
            return res.clone().into_bool().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.variable(*ident).into_bool().unwrap(),
            ExprKind::Call(..) => self.t_call(expr).into_bool().unwrap(),
            ExprKind::Ite(cond, lhs, rhs) => {
                let cond = self.t_bool(cond);
                let lhs = self.t_bool(lhs);
                let rhs = self.t_bool(rhs);
                Bool::branch(&cond, &lhs, &rhs)
            }
            ExprKind::Binary(bin_op, lhs, rhs) => match bin_op.node {
                BinOpKind::And => Bool::and(self.ctx.ctx, &[&self.t_bool(lhs), &self.t_bool(rhs)]),
                BinOpKind::Or => Bool::or(self.ctx.ctx, &[&self.t_bool(lhs), &self.t_bool(rhs)]),
                BinOpKind::Eq | BinOpKind::Ne => {
                    let t_pair = self.t_pair(lhs, rhs);
                    let eq = match t_pair {
                        SymbolicPair::Bools(a, b) => a.smt_eq(&b),
                        SymbolicPair::Ints(a, b) => a.smt_eq(&b),
                        SymbolicPair::UInts(a, b) => a.smt_eq(&b),
                        SymbolicPair::Reals(a, b) => a.smt_eq(&b),
                        SymbolicPair::UReals(a, b) => a.smt_eq(&b),
                        SymbolicPair::EUReals(a, b) => a.smt_eq(&b),
                        SymbolicPair::Lists(a, b) => a.smt_eq(&b),
                        SymbolicPair::Uninterpreteds(a, b) => a.smt_eq(&b),
                    };
                    if bin_op.node == BinOpKind::Ne {
                        eq.not()
                    } else {
                        eq
                    }
                }
                BinOpKind::Impl | BinOpKind::Compare => self.t_bool(lhs).implies(&self.t_bool(rhs)),
                BinOpKind::CoImpl | BinOpKind::CoCompare => {
                    Bool::and(self.ctx.ctx, &[&self.t_bool(lhs).not(), &self.t_bool(rhs)])
                }
                BinOpKind::Inf => self.t_bool(lhs).inf(&self.t_bool(rhs)),
                BinOpKind::Sup => self.t_bool(lhs).sup(&self.t_bool(rhs)),
                BinOpKind::Lt | BinOpKind::Le | BinOpKind::Ge | BinOpKind::Gt => {
                    let smt_ordering = match bin_op.node {
                        BinOpKind::Lt => SmtOrdering::Less,
                        BinOpKind::Le => SmtOrdering::LessOrEqual,
                        BinOpKind::Ge => SmtOrdering::GreaterOrEqual,
                        BinOpKind::Gt => SmtOrdering::Greater,
                        _ => unreachable!(),
                    };
                    let t_pair = self.t_pair(lhs, rhs);
                    match t_pair {
                        SymbolicPair::Bools(a, b) => a.smt_cmp(&b, smt_ordering),
                        SymbolicPair::Ints(a, b) => a.smt_cmp(&b, smt_ordering),
                        SymbolicPair::UInts(a, b) => a.smt_cmp(&b, smt_ordering),
                        SymbolicPair::Reals(a, b) => a.smt_cmp(&b, smt_ordering),
                        SymbolicPair::UReals(a, b) => a.smt_cmp(&b, smt_ordering),
                        SymbolicPair::EUReals(a, b) => a.smt_cmp(&b, smt_ordering),
                        _ => panic!("illegal smtpair {:?}", t_pair),
                    }
                }
                _ => panic!("illegal exprkind {:?} of expression {}", bin_op, expr),
            },
            ExprKind::Unary(un_op, operand) => match un_op.node {
                UnOpKind::Not | UnOpKind::Non => self.t_bool(operand).not(),
                UnOpKind::Parens => self.t_bool(operand),
                UnOpKind::Embed | UnOpKind::Iverson => {
                    panic!("illegal exprkind {:?} of expression {:?}", un_op.node, expr)
                }
            },
            ExprKind::Cast(operand) => {
                panic!("illegal cast to {:?} from {:?}", expr.ty, operand.ty)
            }
            ExprKind::Quant(quant_op, quant_vars, ann, operand) => {
                self.enter_quantifier(quant_vars.iter().map(QuantVar::name));
                let operand = self.t_bool(operand);
                let scope = self.finish_quantifier(quant_op, ann);
                match quant_op.node {
                    QuantOpKind::Forall | QuantOpKind::Inf => {
                        scope.quantify(QuantifierType::Forall, &scope.meta, &operand)
                    }
                    QuantOpKind::Exists | QuantOpKind::Sup => {
                        scope.quantify(QuantifierType::Exists, &scope.meta, &operand)
                    }
                }
            }
            ExprKind::Subst(..) => panic!("illegal exprkind"),
            ExprKind::Lit(lit) => match lit {
                LitKind::Bool(value) => Bool::from_bool(self.ctx.ctx, *value),
                _ => panic!("illegal exprkind {lit:?} of expression {expr:?}"),
            },
        };

        if is_expr_worth_caching(expr) {
            self.cache().insert(expr, Symbolic::Bool(res.clone()));
        }
        self.wrap_if_literal(expr, res)
    }

    fn t_int(&mut self, expr: &Expr) -> Int<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::Int),
            "expr is not of type Int: {expr:?}"
        );

        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache().get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_int().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.variable(*ident).into_int().unwrap(),
            ExprKind::Call(..) => self.t_call(expr).into_int().unwrap(),
            ExprKind::Ite(cond, lhs, rhs) => {
                let cond = self.t_bool(cond);
                let lhs = self.t_int(lhs);
                let rhs = self.t_int(rhs);
                Int::branch(&cond, &lhs, &rhs)
            }
            ExprKind::Binary(bin_op, lhs, rhs) => match bin_op.node {
                BinOpKind::Add => self.t_int(lhs) + self.t_int(rhs),
                BinOpKind::Sub => self.t_int(lhs) - self.t_int(rhs),
                BinOpKind::Mul => self.t_int(lhs) * self.t_int(rhs),
                BinOpKind::Mod => self.t_int(lhs).modulo(&self.t_int(rhs)),
                BinOpKind::Inf => smt_min(&self.t_int(lhs), &self.t_int(rhs)),
                BinOpKind::Sup => smt_max(&self.t_int(lhs), &self.t_int(rhs)),
                _ => panic!("illegal exprkind {:?} of expression {:?}", bin_op, expr),
            },
            ExprKind::Unary(un_op, operand) => match un_op.node {
                UnOpKind::Parens => self.t_int(operand),
                _ => panic!("illegal exprkind {:?} of expression {:?}", un_op, expr),
            },
            ExprKind::Cast(operand) => {
                let operand_ty = operand.ty.as_ref().unwrap();
                match &operand_ty {
                    TyKind::UInt => {
                        let operand = self.t_uint(operand);
                        operand.into_int()
                    }
                    _ => panic!("illegal cast to {:?} from {:?}", expr.ty, operand.ty),
                }
            }
            ExprKind::Quant(_, _, _, _) => todo!(),
            ExprKind::Subst(..) => todo!(),
            ExprKind::Lit(lit) => {
                panic!("illegal exprkind {lit:?} of expression {expr:?}")
            }
        };

        if is_expr_worth_caching(expr) {
            tracing::trace!(ref_count = Shared::ref_count(expr), "caching expr");
            self.cache().insert(expr, Symbolic::Int(res.clone()));
        }
        self.wrap_if_literal(expr, res)
    }

    fn t_uint(&mut self, expr: &Expr) -> UInt<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::UInt),
            "expr is not of type UInt: {expr:?}"
        );

        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache().get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_uint().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.variable(*ident).into_uint().unwrap(),
            ExprKind::Call(..) => self.t_call(expr).into_uint().unwrap(),
            ExprKind::Ite(cond, lhs, rhs) => {
                let cond = self.t_bool(cond);
                let lhs = self.t_uint(lhs);
                let rhs = self.t_uint(rhs);
                UInt::branch(&cond, &lhs, &rhs)
            }
            ExprKind::Binary(bin_op, lhs, rhs) => match bin_op.node {
                BinOpKind::Add => self.t_uint(lhs) + self.t_uint(rhs),
                BinOpKind::Sub => self.t_uint(lhs) - self.t_uint(rhs),
                BinOpKind::Mul => self.t_uint(lhs) * self.t_uint(rhs),
                BinOpKind::Mod => self.t_uint(lhs).modulo(&self.t_uint(rhs)),
                BinOpKind::Inf => smt_min(&self.t_uint(lhs), &self.t_uint(rhs)),
                BinOpKind::Sup => smt_max(&self.t_uint(lhs), &self.t_uint(rhs)),
                _ => panic!("illegal exprkind {:?} of expression {:?}", bin_op, expr),
            },
            ExprKind::Unary(un_op, operand) => match un_op.node {
                UnOpKind::Parens => self.t_uint(operand),
                _ => panic!("illegal exprkind"),
            },
            ExprKind::Cast(operand) => {
                panic!("illegal cast to {:?} from {:?}", expr.ty, operand.ty)
            }
            ExprKind::Quant(_, _, _, _) => todo!(),
            ExprKind::Subst(..) => todo!(),
            ExprKind::Lit(lit) => match lit {
                LitKind::UInt(value) => UInt::from_big_uint(self.ctx.ctx, value),
                _ => panic!("illegal exprkind {lit:?} of expression {expr:?}"),
            },
        };

        if is_expr_worth_caching(expr) {
            tracing::trace!(ref_count = Shared::ref_count(expr), "caching expr");
            self.cache().insert(expr, Symbolic::UInt(res.clone()));
        }

        self.wrap_if_literal(expr, res)
    }

    fn t_real(&mut self, expr: &Expr) -> Real<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::Real),
            "expr is not of type Real: {expr:?}"
        );

        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache().get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_real().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.variable(*ident).into_real().unwrap(),
            ExprKind::Call(..) => self.t_call(expr).into_real().unwrap(),
            ExprKind::Ite(cond, lhs, rhs) => {
                let cond = self.t_bool(cond);
                let lhs = self.t_real(lhs);
                let rhs = self.t_real(rhs);
                Real::branch(&cond, &lhs, &rhs)
            }
            ExprKind::Binary(bin_op, lhs, rhs) => match bin_op.node {
                BinOpKind::Add => self.t_real(lhs) + self.t_real(rhs),
                BinOpKind::Sub => self.t_real(lhs) - self.t_real(rhs),
                BinOpKind::Mul => self.t_real(lhs) * self.t_real(rhs),
                BinOpKind::Div => self.t_real(lhs) / self.t_real(rhs),
                BinOpKind::Inf => smt_min(&self.t_real(lhs), &self.t_real(rhs)),
                BinOpKind::Sup => smt_max(&self.t_real(lhs), &self.t_real(rhs)),
                _ => panic!("illegal exprkind {:?} of expression {:?}", bin_op, expr),
            },
            ExprKind::Unary(un_op, operand) => match un_op.node {
                UnOpKind::Parens => self.t_real(operand),
                _ => panic!("illegal exprkind {:?} of expression {:?}", un_op, expr),
            },
            ExprKind::Cast(operand) => {
                let operand_ty = operand.ty.as_ref().unwrap();
                match &operand_ty {
                    TyKind::UInt => {
                        let operand = self.t_uint(operand);
                        Real::from_int(operand.as_int())
                    }
                    TyKind::Int => {
                        let operand = self.t_int(operand);
                        Real::from_int(&operand)
                    }
                    TyKind::UReal => {
                        let operand = self.t_ureal(operand);
                        operand.into_real()
                    }
                    _ => panic!("illegal cast to {:?} from {:?}", expr.ty, operand.ty),
                }
            }
            ExprKind::Quant(_, _, _, _) => todo!(),
            ExprKind::Subst(..) => todo!(),
            ExprKind::Lit(lit) => {
                panic!("illegal exprkind {lit:?} of expression {expr:?}")
            }
        };

        if is_expr_worth_caching(expr) {
            tracing::trace!(ref_count = Shared::ref_count(expr), "caching expr");
            self.cache().insert(expr, Symbolic::Real(res.clone()));
        }
        self.wrap_if_literal(expr, res)
    }

    fn t_ureal(&mut self, expr: &Expr) -> UReal<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::UReal),
            "expr is not of type UReal: {expr:?}"
        );

        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache().get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_ureal().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.variable(*ident).into_ureal().unwrap(),
            ExprKind::Call(..) => self.t_call(expr).into_ureal().unwrap(),
            ExprKind::Ite(cond, lhs, rhs) => {
                let cond = self.t_bool(cond);
                let lhs = self.t_ureal(lhs);
                let rhs = self.t_ureal(rhs);
                UReal::branch(&cond, &lhs, &rhs)
            }
            ExprKind::Binary(bin_op, lhs, rhs) => match bin_op.node {
                BinOpKind::Add => self.t_ureal(lhs) + self.t_ureal(rhs),
                BinOpKind::Sub => self.t_ureal(lhs) - self.t_ureal(rhs),
                BinOpKind::Mul => self.t_ureal(lhs) * self.t_ureal(rhs),
                BinOpKind::Div => self.t_ureal(lhs) / self.t_ureal(rhs),
                BinOpKind::Inf => smt_min(&self.t_ureal(lhs), &self.t_ureal(rhs)),
                BinOpKind::Sup => smt_max(&self.t_ureal(lhs), &self.t_ureal(rhs)),
                _ => panic!("illegal exprkind {:?} of expression {:?}", bin_op, expr),
            },
            ExprKind::Unary(un_op, operand) => match un_op.node {
                UnOpKind::Parens => self.t_ureal(operand),
                _ => panic!("illegal exprkind {:?} of expression {:?}", un_op, expr),
            },
            ExprKind::Cast(operand) => {
                let operand_ty = operand.ty.as_ref().unwrap();
                match &operand_ty {
                    TyKind::UInt => {
                        let operand = self.t_uint(operand);
                        UReal::from_uint(&operand)
                    }
                    _ => panic!("illegal cast to {:?} from {:?}", expr.ty, operand.ty),
                }
            }
            ExprKind::Quant(_, _, _, _) => todo!(),
            ExprKind::Subst(..) => todo!(),
            ExprKind::Lit(lit) => match lit {
                LitKind::Frac(frac) => {
                    UReal::unchecked_from_real(Real::from_big_rational(self.ctx.ctx, frac))
                }
                _ => panic!("illegal exprkind {lit:?} of expression {expr:?}"),
            },
        };

        if is_expr_worth_caching(expr) {
            tracing::trace!(ref_count = Shared::ref_count(expr), "caching expr");
            self.cache().insert(expr, Symbolic::UReal(res.clone()));
        }

        self.wrap_if_literal(expr, res)
    }

    fn t_eureal(&mut self, expr: &Expr) -> EUReal<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::EUReal),
            "expr is not of type EUReal: {expr:?}"
        );

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.variable(*ident).into_eureal().unwrap(),
            ExprKind::Call(..) => self.t_call(expr).into_eureal().unwrap(),
            ExprKind::Ite(cond, lhs, rhs) => {
                let cond = self.t_bool(cond);
                let lhs = self.t_eureal(lhs);
                let rhs = self.t_eureal(rhs);
                EUReal::branch(&cond, &lhs, &rhs)
            }
            ExprKind::Binary(bin_op, lhs, rhs) => {
                let lhs = self.t_eureal(lhs);
                let rhs = self.t_eureal(rhs);
                match bin_op.node {
                    BinOpKind::Add => lhs + rhs,
                    BinOpKind::Sub => lhs - rhs,
                    BinOpKind::Mul => lhs * rhs,
                    BinOpKind::Inf => lhs.inf(&rhs),
                    BinOpKind::Sup => lhs.sup(&rhs),
                    BinOpKind::Impl => lhs.implication(&rhs),
                    BinOpKind::CoImpl => lhs.coimplication(&rhs),
                    BinOpKind::Compare => lhs.compare(&rhs),
                    BinOpKind::CoCompare => lhs.cocompare(&rhs),
                    _ => panic!("illegal exprkind {:?} of expression {:?}", bin_op, expr),
                }
            }
            ExprKind::Unary(un_op, operand) => match un_op.node {
                UnOpKind::Not => self.t_eureal(operand).negate(),
                UnOpKind::Non => self.t_eureal(operand).conegate(),
                UnOpKind::Embed => {
                    let operand = self.t_bool(operand);
                    smt_bool_embed(self.ctx.eureal(), &operand)
                }
                UnOpKind::Iverson => {
                    let operand = self.t_bool(operand);
                    EUReal::iverson(self.ctx.eureal(), &operand)
                }
                UnOpKind::Parens => self.t_eureal(operand),
            },
            ExprKind::Cast(operand) => {
                let operand_ty = operand.ty.as_ref().unwrap();
                match &operand_ty {
                    TyKind::UInt => {
                        let operand = self.t_uint(operand);
                        EUReal::from_uint(self.ctx.eureal(), &operand)
                    }
                    TyKind::UReal => {
                        let operand = self.t_ureal(operand);
                        EUReal::from_ureal(self.ctx.eureal(), &operand)
                    }
                    _ => panic!("illegal cast to {:?} from {:?}", expr.ty, operand.ty),
                }
            }
            ExprKind::Quant(op, vars, ann, operand) => {
                self.enter_quantifier(vars.iter().map(QuantVar::name));
                let body = self.t_eureal(operand);
                let mut binder = self.finish_quantifier(op, ann);
                // allow MBQI for the quantified bounds even in selective MBQI mode.
                binder.meta.mbqi = true;
                let enclosing = self.scope.current_scope_mut();
                match op.node {
                    QuantOpKind::Inf => body.infimum(&binder, enclosing),
                    QuantOpKind::Sup => body.supremum(&binder, enclosing),
                    _ => unreachable!(),
                }
            }
            ExprKind::Subst(..) => panic!("illegal exprkind"),
            ExprKind::Lit(lit) => match lit {
                LitKind::Infinity => EUReal::infinity(self.ctx.eureal()),
                LitKind::Frac(frac) => EUReal::from_ureal(
                    self.ctx.eureal(),
                    &UReal::unchecked_from_real(Real::from_big_rational(self.ctx.ctx, frac)),
                ),
                _ => panic!("illegal exprkind {lit:?} of expression {expr:?}"),
            },
        };
        self.wrap_if_literal(expr, res)
    }

    fn t_uninterpreted(&mut self, expr: &Expr) -> Dynamic<'ctx> {
        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache().get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_uninterpreted().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.variable(*ident).into_uninterpreted().unwrap(),
            ExprKind::Call(..) => self.t_call(expr).into_uninterpreted().unwrap(),
            ExprKind::Ite(cond, lhs, rhs) => {
                let cond = self.t_bool(cond);
                let lhs = self.t_uninterpreted(lhs);
                let rhs = self.t_uninterpreted(rhs);
                Dynamic::branch(&cond, &lhs, &rhs)
            }
            ExprKind::Binary(_, _, _) => panic!("illegal exprkind"),
            ExprKind::Unary(un_op, operand) => match un_op.node {
                UnOpKind::Parens => self.t_uninterpreted(operand),
                _ => panic!("illegal exprkind {:?} of expression {:?}", un_op.node, expr),
            },
            ExprKind::Cast(_) => panic!("illegal exprkind"),
            ExprKind::Quant(_, _, _, _) => todo!(),
            ExprKind::Subst(..) => todo!(),
            ExprKind::Lit(lit) => {
                panic!("illegal exprkind {lit:?} of expression {expr:?}")
            }
        };

        if is_expr_worth_caching(expr) {
            tracing::trace!(ref_count = Shared::ref_count(expr), "caching expr");
            self.cache()
                .insert(expr, Symbolic::Uninterpreted(res.clone()));
        }
        self.wrap_if_literal(expr, res)
    }

    fn t_list(&mut self, expr: &Expr) -> List<'ctx> {
        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache().get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_list().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.variable(*ident).into_list().unwrap(),
            ExprKind::Call(..) => self.t_call(expr).into_list().unwrap(),
            ExprKind::Ite(cond, lhs, rhs) => {
                let cond = self.t_bool(cond);
                let lhs = self.t_list(lhs);
                let rhs = self.t_list(rhs);
                List::branch(&cond, &lhs, &rhs)
            }
            ExprKind::Binary(_, _, _) => panic!("illegal exprkind"),
            ExprKind::Unary(un_op, operand) => match un_op.node {
                UnOpKind::Parens => self.t_list(operand),
                _ => panic!("illegal exprkind"),
            },
            ExprKind::Cast(_) => panic!("illegal exprkind"),
            ExprKind::Quant(_, _, _, _) => unreachable!(),
            ExprKind::Subst(..) => unreachable!(),
            ExprKind::Lit(_) => panic!("illegal exprkind"),
        };

        if is_expr_worth_caching(expr) {
            tracing::trace!(ref_count = Shared::ref_count(expr), "caching expr");
            self.cache().insert(expr, Symbolic::List(res.clone()));
        }
        res
    }

    /// Call to a function.
    fn t_call(&mut self, expr: &Expr) -> Symbolic<'ctx> {
        let ExprKind::Call(name, args) = &expr.kind else {
            unreachable!()
        };
        let args = args.iter().map(|arg| self.t_symbolic(arg)).collect_vec();
        match self.ctx.tcx().get(*name).as_deref() {
            Some(DeclKind::FuncDecl(func)) => {
                self.ctx
                    .function_encoder()
                    .translate_call(self.ctx, &func.borrow(), args)
            }
            Some(DeclKind::FuncIntrin(intrin)) => {
                intrin.translate_call(self.ctx, expr.ty.as_ref().unwrap(), &args)
            }
            res => panic!("cannot call {res:?}"),
        }
    }

    fn t_pair(&mut self, a: &Expr, b: &Expr) -> SymbolicPair<'ctx> {
        let t_a = self.t_symbolic(a);
        let t_b = self.t_symbolic(b);
        SymbolicPair::from_untypeds(t_a, t_b)
            .unwrap_or_else(|| panic!("type mismatch during translation: {a:?} and {b:?}"))
    }

    /// Translate our [`Trigger`]s to z3's [`Pattern`]s.
    fn t_triggers(&mut self, triggers: &[Trigger]) -> Vec<Pattern<'ctx>> {
        triggers
            .iter()
            .filter_map(|trigger| {
                let terms = self.with_local_scope(|t| {
                    trigger
                        .terms()
                        .iter()
                        .map(|term| t.t_symbolic(term).into_dynamic(t.ctx))
                        .collect_vec()
                });
                // a pattern on this quantifier cannot refer to variables bound inside its body.
                if !terms.locals.is_empty() {
                    tracing::warn!(
                        "Omitting trigger with locally bound SMT variables: {trigger:?}"
                    );
                    return None;
                }
                // substituting a `UInt` subtraction can introduce an `ite`, which Z3 rejects in patterns.
                if terms.term.iter().any(contains_ite) {
                    tracing::warn!(
                        "Omitting @trigger({}) because Z3 rejects `ite` in patterns",
                        pretty_string(trigger)
                    );
                    return None;
                }
                let terms = terms
                    .term
                    .iter()
                    .map(|term| term as &dyn Ast<'ctx>)
                    .collect_vec();
                Some(Pattern::new(self.ctx.ctx, &terms))
            })
            .collect()
    }
}

fn is_expr_worth_caching(expr: &Expr) -> bool {
    Shared::ref_count(expr) > 2
}

/// Shared expression nodes translated under the bindings and literal markers of one scope.
#[derive(Default)]
struct TranslateCache<'ctx> {
    entries: HashMap<CacheExpr, Symbolic<'ctx>>,
}

impl<'ctx> TranslateCache<'ctx> {
    fn insert(&mut self, expr: &Expr, value: Symbolic<'ctx>) {
        self.entries.insert(CacheExpr::new(expr.clone()), value);
    }

    fn clear(&mut self) {
        self.entries.clear();
    }

    fn get(&self, expr: &Expr) -> Option<&Symbolic<'ctx>> {
        self.entries.get(CacheExpr::ref_cast(expr))
    }
}

type CacheExpr = RefEqShared<ExprData>;

#[cfg(test)]
mod binding_tests {
    use super::*;
    use crate::{
        ast::{ExprBuilder, QuantOpKind, Span, TyKind, VarKind},
        smt::{DepConfig, funcs::axiomatic::AxiomaticFunctionEncoder, symbolic::ScopeSymbolic},
        tyctx::TyCtx,
    };
    use z3::{Context, SatResult, Solver, ast::Int};

    #[test]
    fn leaving_a_quantifier_restores_the_outer_binding_and_its_constraints() {
        let tcx = TyCtx::new(TyKind::EUReal);
        let span = Span::dummy_span();
        let x = tcx.declare_fresh_var("x", span, TyKind::UInt, VarKind::Quant);
        let expr = ExprBuilder::new(span).var(x, &tcx);
        let ctx = Context::new(&z3::Config::new());
        let smt = SmtCtx::new(
            &ctx,
            &tcx,
            Box::new(AxiomaticFunctionEncoder::default()),
            DepConfig::All,
        );
        let mut translate = TranslateExprs::new(&smt);

        translate.enter_quantifier([x]);
        let outer = translate.t_uint(&expr).into_int();
        translate.enter_quantifier([x]);
        let inner = translate.t_uint(&expr).into_int();
        assert_ne!(outer, inner);

        // each fresh solver must receive precisely the type constraints that are still in scope.
        let inner_is_negative = inner.lt(&Int::from_i64(&ctx, 0));
        let check = |translate: &TranslateExprs| {
            let solver = Solver::new(&ctx);
            for formula in translate.assumptions() {
                solver.assert(formula);
            }
            solver.assert(&inner_is_negative);
            solver.check()
        };
        assert_eq!(check(&translate), SatResult::Unsat);
        translate.leave_quantifier();
        assert_eq!(translate.t_uint(&expr).as_int(), &outer);
        assert_eq!(check(&translate), SatResult::Sat);
        translate.leave_quantifier();
    }

    #[test]
    fn scoped_translation_uses_only_supplied_bindings_and_returns_its_definitions() {
        let tcx = TyCtx::new(TyKind::EUReal);
        let span = Span::dummy_span();
        let builder = ExprBuilder::new(span);
        let x = tcx.declare_fresh_var("x", span, TyKind::Bool, VarKind::Input);
        let y = tcx.declare_fresh_var("y", span, TyKind::Bool, VarKind::Quant);
        // sup y: Bool. [x || y] equals 1 for both values of x.
        let either = builder.or(builder.var(x, &tcx), builder.var(y, &tcx));
        let indicator = builder.iverson(either);
        let sup = builder.quant(QuantOpKind::Sup, [y], indicator);
        let eq = builder.eq(sup, builder.one_lit(&TyKind::EUReal));
        let shared = builder.and(eq.clone(), eq.clone());

        let ctx = Context::new(&z3::Config::new());
        let smt = SmtCtx::new(
            &ctx,
            &tcx,
            Box::new(AxiomaticFunctionEncoder::default()),
            DepConfig::All,
        );
        let mut bindings = VariableBindings::default();
        assert_eq!(
            translate_in(&smt, &bindings, |t| t.translate_bool(&shared)).err(),
            Some(TranslationError::UnboundVariable(x))
        );
        bindings.bind(x, ScopeSymbolic::fresh_variable(&smt, x));

        for _ in 0..2 {
            let result = translate_in(&smt, &bindings, |t| t.translate_bool(&shared)).unwrap();
            let solver = Solver::new(&ctx);
            solver.assert(&result.locals.exists(
                &QuantifierMeta::local_definitions(),
                &Bool::from_bool(&ctx, true),
            ));
            assert_eq!(solver.check(), SatResult::Sat);
            solver.assert(&result.forall_locals().not());
            assert_eq!(solver.check(), SatResult::Unsat);
        }
    }
}
