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
        BinOpKind, DeclKind, Expr, ExprData, ExprKind, Ident, LitKind, QuantOpKind, QuantVar,
        Trigger, TyKind, UnOpKind,
    },
    smt::funcs::fuel::literals::LiteralExprSet,
    util::{RefEqShared, Shared},
};

use super::{
    SmtCtx,
    symbolic::{ScopeSymbolic, Symbolic, SymbolicPair},
};
use z3rro::{
    List, LitWrap, SmtBranch, SmtEq, UInt, UReal,
    eureal::EUReal,
    orders::{
        SmtCompleteLattice, SmtExtremumVars, SmtGodel, SmtLattice, SmtOrdering, SmtPartialOrd,
        smt_bool_embed, smt_max, smt_min,
    },
    quantifiers::QuantifierMeta,
    scope::SmtScope,
};

/// Binds each declared HeyVL [`Ident`] to an SMT value, supplied by the caller or allocated on first use.
/// The SMT scope also includes variables introduced by the encoding, such as fuel, that have no corresponding `Ident`.
///
/// For example, if a function binds `n: UInt` to `k: Int` and introduces fuel `f: Fuel`, [`Self::lookup`] maps `n` to `k`.
/// [`Self::smt_scope`] supplies both variables and the constraint `k ≥ 0` for an axiom of the form `∀ k: Int, f: Fuel. k ≥ 0 ⇒ P(f, k)`.
#[derive(Clone, Default)]
pub struct VariableBindings<'ctx> {
    /// One cell per HeyVL name, in declaration order.
    /// A function parameter starts with its supplied value, while entering `forall n` declares `n` with an empty cell.
    /// Once filled, the cell holds a [`ScopeSymbolic`] pairing the value with its underlying SMT variables and type constraints.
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

/// A stack of binders with a shared set of free-variable bindings.
/// In `forall x: UInt. exists y: UInt. x + y == u`, the inner binder supplies `y`, the outer binder supplies `x`, and the free-variable bindings supply `u`.
#[derive(Default)]
struct ScopeStack<'smt, 'ctx> {
    /// Each free name denotes the same SMT value throughout this translation.
    free: VariableBindings<'ctx>,
    /// Binders from outermost to innermost.
    /// A caller can lend bindings to this translation, and each nested quantifier owns the names it declares.
    binders: Vec<Cow<'smt, VariableBindings<'ctx>>>,
}

impl<'smt, 'ctx> ScopeStack<'smt, 'ctx> {
    fn with_bindings(bindings: &'smt VariableBindings<'ctx>) -> Self {
        Self {
            binders: vec![Cow::Borrowed(bindings)],
            ..Self::default()
        }
    }

    fn free_variables(&self) -> &VariableBindings<'ctx> {
        &self.free
    }

    fn enter_quantifier(&mut self, names: impl IntoIterator<Item = Ident>) {
        self.binders
            .push(Cow::Owned(VariableBindings::declare(names)));
    }

    fn leave_quantifier(&mut self) {
        assert!(
            matches!(self.binders.pop(), Some(Cow::Owned(_))),
            "expected an open HeyVL quantifier"
        );
    }

    /// Construct the SMT scope for the quantifier whose body is being translated.
    fn innermost_quantifier_scope(&self, ctx: &SmtCtx<'ctx>) -> SmtScope<'ctx> {
        self.binders
            .last()
            .expect("expected an open HeyVL quantifier")
            .smt_scope(ctx)
    }

    /// Search the binders from innermost to outermost.
    /// If none declares `name`, reuse or create its entry in `free`.
    fn variable(&mut self, ctx: &SmtCtx<'ctx>, name: Ident) -> Symbolic<'ctx> {
        if let Some(value) = self
            .binders
            .iter()
            .rev()
            .find_map(|binder| binder.lookup(ctx, name))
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

    /// The SMT variables and type constraints of all enclosing binders, in binding order.
    fn quantified_variables(&self, ctx: &SmtCtx<'ctx>) -> SmtScope<'ctx> {
        let mut scope = SmtScope::new();
        scope.extend(self.binders.iter().flat_map(|binder| binder.scopes(ctx)));
        scope
    }

    fn constraints(&self) -> impl Iterator<Item = &Bool<'ctx>> {
        self.free
            .constraints()
            .chain(self.binders.iter().flat_map(|binder| binder.constraints()))
    }
}

/// A translated term and the formulas defining any fresh symbols used in it.
#[must_use]
pub struct TranslatedExpr<'ctx, T> {
    /// The value of the expression under the supplied variable bindings.
    pub term: T,
    /// Assert these formulas as axioms in the SMT context that uses `term`.
    pub definitions: Vec<Bool<'ctx>>,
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

/// Translate an expression whose free HeyVL names must all be supplied in `bindings`.
/// For example, `x` is free in the subexpression `x + 1` even when its caller supplies `x` from an enclosing quantifier.
/// Reports the first free name missing from the bindings.
/// Each call keeps its own cache so that the returned definitions cover every fresh symbol introduced by this translation.
pub fn translate_in<'ctx>(
    ctx: &SmtCtx<'ctx>,
    bindings: &VariableBindings<'ctx>,
    expr: &Expr,
) -> Result<TranslatedExpr<'ctx, Symbolic<'ctx>>, TranslationError> {
    translate_in_with_literals(ctx, bindings, expr, &LiteralExprSet::default())
}

/// Translate under the same bindings while marking the selected subexpressions as literals.
pub fn translate_in_with_literals<'ctx>(
    ctx: &SmtCtx<'ctx>,
    bindings: &VariableBindings<'ctx>,
    expr: &Expr,
    literals: &LiteralExprSet,
) -> Result<TranslatedExpr<'ctx, Symbolic<'ctx>>, TranslationError> {
    let mut translate = TranslateExprs {
        scope: ScopeStack::with_bindings(bindings),
        literal_exprs: Cow::Borrowed(literals),
        ..TranslateExprs::new(ctx)
    };

    let term = translate.t_symbolic(expr);
    if let Some(name) = translate.free_variables().idents().next() {
        return Err(TranslationError::UnboundVariable(name));
    }

    Ok(TranslatedExpr {
        term,
        definitions: translate.definitions,
    })
}

/// Translates HeyVL expressions in a shared formula scope.
pub struct TranslateExprs<'smt, 'ctx> {
    /// SMT sorts and function declarations used to interpret the formula.
    pub ctx: &'smt SmtCtx<'ctx>,
    /// Resolves each HeyVL name at its occurrence in the formula.
    scope: ScopeStack<'smt, 'ctx>,
    /// Axioms defining fresh SMT symbols introduced by the translation.
    definitions: Vec<Bool<'ctx>>,

    /// Shared expression nodes translated under the current bindings and literal markers.
    cache: TranslateCache<'ctx>,
    /// Subexpressions marked as literals for this traversal.
    literal_exprs: Cow<'smt, LiteralExprSet>,
}

impl<'smt, 'ctx> TranslateExprs<'smt, 'ctx> {
    pub fn new(ctx: &'smt SmtCtx<'ctx>) -> Self {
        TranslateExprs {
            ctx,
            scope: ScopeStack::default(),
            definitions: Vec::new(),
            cache: TranslateCache::new(),
            literal_exprs: Cow::Owned(LiteralExprSet::default()),
        }
    }

    /// The free variables allocated while translating these expressions.
    pub fn free_variables(&self) -> &VariableBindings<'ctx> {
        self.scope.free_variables()
    }

    /// The formulas needed to check the current term in this scope.
    /// These constrain its inputs and open SMT variables and define generated symbols.
    pub fn assumptions(&self) -> impl Iterator<Item = &Bool<'ctx>> {
        self.scope.constraints().chain(&self.definitions)
    }

    /// Enter a HeyVL quantifier's lexical scope without allocating SMT constants.
    pub fn enter_quantifier(&mut self, vars: impl IntoIterator<Item = Ident>) {
        self.cache.push();
        self.scope.enter_quantifier(vars);
    }

    /// Restore the enclosing bindings and their translation cache.
    pub fn leave_quantifier(&mut self) {
        self.cache.pop();
        self.scope.leave_quantifier();
    }

    /// Translate the body and its triggers under the variables of an SMT quantifier.
    fn with_quantifier<R>(
        &mut self,
        vars: &[QuantVar],
        f: impl FnOnce(&mut Self) -> R,
    ) -> (SmtScope<'ctx>, R) {
        self.enter_quantifier(vars.iter().map(QuantVar::name));
        let scope = self.scope.innermost_quantifier_scope(self.ctx);
        let body = f(self);
        self.leave_quantifier();
        (scope, body)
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
        self.clear_cache();
    }

    pub fn clear_cache(&mut self) {
        self.cache.clear();
    }

    fn wrap_if_literal<A: LitWrap<'ctx>>(&self, expr: &Expr, ast: A) -> A {
        if self.literal_exprs.is_literal(expr) {
            ast.lit_wrap(self.ctx)
        } else {
            ast
        }
    }

    pub fn t_symbolic(&mut self, expr: &Expr) -> Symbolic<'ctx> {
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

    pub fn t_bool(&mut self, expr: &Expr) -> Bool<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::Bool),
            "expr is not of type Bool: {expr:?}"
        );

        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache.get(expr)
        {
            return res.clone().into_bool().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.scope.variable(self.ctx, *ident).into_bool().unwrap(),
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
                let (scope, (operand, patterns)) = self.with_quantifier(quant_vars, |this| {
                    (this.t_bool(operand), this.t_triggers(&ann.triggers))
                });
                let qid = format!("span{:?}", quant_op.span);
                let mut meta = QuantifierMeta::new(qid);
                meta.set_patterns(patterns);
                meta.mbqi = ann.mbqi;

                match quant_op.node {
                    QuantOpKind::Forall | QuantOpKind::Inf => scope.forall(&meta, &operand),
                    QuantOpKind::Exists | QuantOpKind::Sup => scope.exists(&meta, &operand),
                }
            }
            ExprKind::Subst(..) => panic!("illegal exprkind"),
            ExprKind::Lit(lit) => match lit {
                LitKind::Bool(value) => Bool::from_bool(self.ctx.ctx, *value),
                _ => panic!("illegal exprkind {lit:?} of expression {expr:?}"),
            },
        };

        if is_expr_worth_caching(expr) {
            self.cache.insert(expr, Symbolic::Bool(res.clone()));
        }
        self.wrap_if_literal(expr, res)
    }

    pub fn t_int(&mut self, expr: &Expr) -> Int<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::Int),
            "expr is not of type Int: {expr:?}"
        );

        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache.get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_int().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.scope.variable(self.ctx, *ident).into_int().unwrap(),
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
            self.cache.insert(expr, Symbolic::Int(res.clone()));
        }
        self.wrap_if_literal(expr, res)
    }

    pub fn t_uint(&mut self, expr: &Expr) -> UInt<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::UInt),
            "expr is not of type UInt: {expr:?}"
        );

        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache.get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_uint().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.scope.variable(self.ctx, *ident).into_uint().unwrap(),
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
            self.cache.insert(expr, Symbolic::UInt(res.clone()));
        }

        self.wrap_if_literal(expr, res)
    }

    pub fn t_real(&mut self, expr: &Expr) -> Real<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::Real),
            "expr is not of type Real: {expr:?}"
        );

        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache.get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_real().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.scope.variable(self.ctx, *ident).into_real().unwrap(),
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
            self.cache.insert(expr, Symbolic::Real(res.clone()));
        }
        self.wrap_if_literal(expr, res)
    }

    pub fn t_ureal(&mut self, expr: &Expr) -> UReal<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::UReal),
            "expr is not of type UReal: {expr:?}"
        );

        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache.get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_ureal().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.scope.variable(self.ctx, *ident).into_ureal().unwrap(),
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
            self.cache.insert(expr, Symbolic::UReal(res.clone()));
        }

        self.wrap_if_literal(expr, res)
    }

    pub fn t_eureal(&mut self, expr: &Expr) -> EUReal<'ctx> {
        assert_eq!(
            &expr.ty,
            &Some(TyKind::EUReal),
            "expr is not of type EUReal: {expr:?}"
        );

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.scope.variable(self.ctx, *ident).into_eureal().unwrap(),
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
            ExprKind::Quant(quant_op, quant_vars, ann, operand) => {
                let (quantified, (operand, patterns)) = self.with_quantifier(quant_vars, |this| {
                    (this.t_eureal(operand), this.t_triggers(&ann.triggers))
                });
                // in `inf y. x + y`, the axioms quantify over y and define a witness for each enclosing value of x.
                let vars = SmtExtremumVars {
                    quantified,
                    skolem_args: self.scope.quantified_variables(self.ctx),
                };
                let qid = format!("span{:?}", quant_op.span);

                let mut meta = QuantifierMeta::new(qid);
                meta.set_patterns(patterns);
                // always allow MBQI for the quantifiers generated by the
                // infimum/supremum encoding, otherwise they never work
                meta.mbqi = true;

                match quant_op.node {
                    QuantOpKind::Inf => operand.infimum(vars, meta, &mut self.definitions),
                    QuantOpKind::Sup => operand.supremum(vars, meta, &mut self.definitions),
                    QuantOpKind::Forall | QuantOpKind::Exists => panic!("illegal quantopkind"),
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

    pub fn t_uninterpreted(&mut self, expr: &Expr) -> Dynamic<'ctx> {
        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache.get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_uninterpreted().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self
                .scope
                .variable(self.ctx, *ident)
                .into_uninterpreted()
                .unwrap(),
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
            self.cache
                .insert(expr, Symbolic::Uninterpreted(res.clone()));
        }
        self.wrap_if_literal(expr, res)
    }

    pub fn t_list(&mut self, expr: &Expr) -> List<'ctx> {
        if is_expr_worth_caching(expr)
            && let Some(res) = self.cache.get(expr)
        {
            tracing::trace!(ref_count = Shared::ref_count(expr), "uncaching expr");
            return res.clone().into_list().unwrap();
        }

        let res = match &expr.kind {
            ExprKind::Var(ident) => self.scope.variable(self.ctx, *ident).into_list().unwrap(),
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
            self.cache.insert(expr, Symbolic::List(res.clone()));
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
    pub fn t_triggers(&mut self, triggers: &[Trigger]) -> Vec<Pattern<'ctx>> {
        triggers
            .iter()
            .map(|trigger| {
                let terms: Vec<_> = trigger
                    .terms()
                    .iter()
                    .map(|term| self.t_symbolic(term).into_dynamic(self.ctx))
                    .collect();
                let terms_ref: Vec<_> = terms.iter().map(|term| term as &dyn Ast).collect();
                Pattern::new(self.ctx.ctx, &terms_ref)
            })
            .collect()
    }
}

fn is_expr_worth_caching(expr: &Expr) -> bool {
    Shared::ref_count(expr) > 2
}

struct TranslateCache<'ctx> {
    cache: Vec<HashMap<CacheExpr, Symbolic<'ctx>>>,
}

impl<'ctx> TranslateCache<'ctx> {
    fn new() -> Self {
        TranslateCache {
            cache: vec![HashMap::new()],
        }
    }

    fn push(&mut self) {
        self.cache.push(HashMap::new());
    }

    fn pop(&mut self) {
        self.cache.pop();
    }

    fn insert(&mut self, expr: &Expr, value: Symbolic<'ctx>) {
        let cache_expr = CacheExpr::new(expr.clone());
        self.cache.last_mut().unwrap().insert(cache_expr, value);
    }

    fn get(&self, expr: &Expr) -> Option<&Symbolic<'ctx>> {
        self.cache.last().unwrap().get(CacheExpr::ref_cast(expr))
    }

    /// Clear all levels of the cache.
    fn clear(&mut self) {
        for cache in &mut self.cache {
            cache.clear();
        }
    }
}

type CacheExpr = RefEqShared<ExprData>;

#[cfg(test)]
mod binding_tests {
    use super::*;
    use crate::{
        ast::{BinOpKind, ExprBuilder, QuantOpKind, Span, TyKind, UnOpKind, VarKind},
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
        let either = builder.binary(
            BinOpKind::Or,
            Some(TyKind::Bool),
            builder.var(x, &tcx),
            builder.var(y, &tcx),
        );
        let indicator = builder.unary(UnOpKind::Iverson, Some(TyKind::EUReal), either);
        let sup = builder.quant(QuantOpKind::Sup, [y], indicator);
        let eq = builder.binary(
            BinOpKind::Eq,
            Some(TyKind::Bool),
            sup,
            builder.one_lit(&TyKind::EUReal),
        );
        let shared = builder.binary(BinOpKind::And, Some(TyKind::Bool), eq.clone(), eq.clone());

        let ctx = Context::new(&z3::Config::new());
        let smt = SmtCtx::new(
            &ctx,
            &tcx,
            Box::new(AxiomaticFunctionEncoder::default()),
            DepConfig::All,
        );
        let mut bindings = VariableBindings::default();
        assert_eq!(
            translate_in(&smt, &bindings, &shared).err(),
            Some(TranslationError::UnboundVariable(x))
        );
        bindings.bind(x, ScopeSymbolic::fresh_variable(&smt, x));

        for _ in 0..2 {
            let result = translate_in(&smt, &bindings, &shared).unwrap();
            let solver = Solver::new(&ctx);
            for definition in result.definitions {
                solver.assert(&definition);
            }
            assert_eq!(solver.check(), SatResult::Sat);
            solver.assert(&result.term.into_bool().unwrap().not());
            assert_eq!(solver.check(), SatResult::Unsat);
        }
    }
}
