//! Abstract representation of expressions.

use std::fmt;

use itertools::Itertools;
use num::{BigInt, BigRational, BigUint, One, Zero};
use smallvec::SmallVec;
use z3rro::eureal::ConcreteEUReal;

use crate::{
    pretty::{Doc, SimplePretty, parens_group, pretty_list},
    tyctx::TyCtx,
    util::{Shared, ThinSlice},
};

use super::{DeclKind, DeclRef, Ident, Span, Spanned, Symbol, TyKind, VarDecl};

/// A [`Shared`] reference to [`ExprData`]. Automatically clones when a mutable
/// reference is taken.
pub type Expr = Shared<ExprData>;

impl Expr {
    /// Replace this expression with another expression in-place.
    ///
    /// The alternative would be to simply clone this expression and then
    /// overwrite the original location with the new expression. However, would
    /// cause an unnecessary clone of the underlying [`ExprData`].
    pub fn replace_with(&mut self, f: impl FnOnce(Expr) -> Expr) {
        let default = || ExprBuilder::new(Span::dummy_span()).bool_lit(false);
        replace_with::replace_with(self, default, f)
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.pretty().render_fmt(80, f)
    }
}

#[derive(Debug, Clone)]
pub struct ExprData {
    pub kind: ExprKind,
    pub ty: Option<TyKind>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    /// A variable.
    Var(Ident),
    /// A call to a procedure or function.
    Call(Ident, Vec<Expr>),
    /// Boolean if-then-else
    Ite(Expr, Expr, Expr),
    /// Use of a binary operator.
    Binary(BinOp, Expr, Expr),
    /// Use of an unary operator.
    Unary(UnOp, Expr),
    /// Type casting.
    Cast(Expr),
    /// A quantifier over some variables.
    Quant(QuantOp, Vec<QuantVar>, QuantAnn, Expr),
    /// A simultaneous substitution `expr[x -> e, ...]`.
    /// Each right-hand side is evaluated in the enclosing scope.
    Subst(SmallVec<[(Ident, Expr); 1]>, Expr),
    /// A value literal.
    Lit(LitKind),
}

impl Expr {
    /// Return a list of references to all _direct_ children of this expression.
    pub fn children(&self) -> Vec<&Expr> {
        match &self.kind {
            ExprKind::Var(_) | ExprKind::Lit(_) => vec![],
            ExprKind::Call(_, args) => args.iter().collect(),
            ExprKind::Ite(cond, branch1, branch2) => vec![cond, branch1, branch2],
            ExprKind::Binary(_, lhs, rhs) => vec![lhs, rhs],
            ExprKind::Unary(_, operand) => vec![operand],
            ExprKind::Cast(operand) => vec![operand],
            ExprKind::Quant(_, _, ann, expr) => ann
                .triggers
                .iter()
                .flat_map(Trigger::terms)
                .chain(std::iter::once(expr))
                .collect(),
            ExprKind::Subst(substs, expr) => substs
                .iter()
                .map(|(_, value)| value)
                .chain(std::iter::once(expr))
                .collect(),
        }
    }
}

impl SimplePretty for Expr {
    fn pretty(&self) -> Doc {
        self.pretty_in(ExprFormat::Explicit)
    }
}

/// AST dumps and parser diagnostics keep grouping and casts explicit.
/// In HeyVL, a surrounding type annotation or the other operand can supply a type.
#[derive(Clone, Copy)]
enum ExprFormat<'a> {
    Explicit,
    HeyVL(&'a TyCtx),
    Inferred(&'a TyCtx),
}

impl Expr {
    /// Print an expectation in HeyVL syntax.
    pub fn pretty_heyvl(&self, tcx: &TyCtx) -> Doc {
        self.pretty_in(ExprFormat::Inferred(tcx))
    }

    fn pretty_in(&self, format: ExprFormat) -> Doc {
        use ExprFormat::*;
        let compact = !matches!(format, Explicit);
        let (typed, inferred) = match format {
            Explicit => (Explicit, Explicit),
            HeyVL(tcx) | Inferred(tcx) => (HeyVL(tcx), Inferred(tcx)),
        };
        let print = |expr: &Expr| expr.pretty_in(typed);
        let operand = |expr: &Expr, style, parent: Option<BinOpKind>| {
            let doc = expr.pretty_in(style);
            if expr.needs_parens(style, parent) {
                parens_group(doc)
            } else {
                doc
            }
        };
        // one operand fixes the common type, e.g. cast(Int, 0) - 1
        let unified = |rhs: &Expr| {
            if matches!(format, Inferred(_)) && self.ty == Some(TyKind::EUReal) {
                (inferred, inferred)
            } else if matches!(rhs.kind, ExprKind::Cast(_))
                || (rhs.ty == Some(TyKind::EUReal)
                    && matches!(rhs.kind, ExprKind::Lit(LitKind::Frac(_))))
            {
                (typed, inferred)
            } else {
                (inferred, typed)
            }
        };
        let res = match &self.kind {
            ExprKind::Var(ident) => Doc::as_string(ident.name),
            ExprKind::Call(ident, args) => Doc::as_string(ident.name).append(parens_group(
                pretty_list(args.iter().map(|arg| arg.pretty_in(inferred))),
            )),
            ExprKind::Ite(cond, a, b) => {
                let (left, right) = unified(b);
                Doc::text("ite").append(parens_group(pretty_list([
                    print(cond),
                    a.pretty_in(left),
                    b.pretty_in(right),
                ])))
            }
            ExprKind::Binary(op, lhs, rhs) => {
                let (left, right) = match op.node {
                    BinOpKind::Impl
                    | BinOpKind::CoImpl
                    | BinOpKind::Compare
                    | BinOpKind::CoCompare => (typed, typed),
                    BinOpKind::Div if self.ty == Some(TyKind::UReal) => (inferred, inferred),
                    _ => unified(rhs),
                };
                let symbol = if compact {
                    op.node.as_ascii()
                } else {
                    op.node.as_str()
                };
                let doc = operand(lhs, left, Some(op.node))
                    .append(if compact { Doc::line() } else { Doc::space() })
                    .append(symbol)
                    .append(Doc::space())
                    .append(operand(rhs, right, Some(op.node)));
                if compact { doc } else { parens_group(doc) }
            }
            ExprKind::Unary(op, expr) => match op.node {
                UnOpKind::Not | UnOpKind::Non => Doc::text(op.node.as_str())
                    .append(if compact { "" } else { " " })
                    .append(operand(expr, typed, None)),
                UnOpKind::Embed => Doc::text("?(").append(print(expr)).append(")"),
                UnOpKind::Iverson => Doc::text("[").append(print(expr)).append("]"),
                UnOpKind::Parens if compact => expr.pretty_in(format),
                UnOpKind::Parens => parens_group(print(expr)),
            },
            ExprKind::Cast(expr) if matches!(format, Inferred(_)) => expr.pretty_in(inferred),
            ExprKind::Cast(expr) => Doc::text("cast").append(parens_group(pretty_list([
                self.ty.as_ref().unwrap().pretty(),
                expr.pretty_in(inferred),
            ]))),
            ExprKind::Quant(op, vars, ann, body) => {
                let vars = pretty_list(vars.iter().map(|var| {
                    match (typed, var) {
                        (HeyVL(tcx), QuantVar::Shadow(name)) => Doc::as_string(name.name)
                            .append(": ")
                            .append(tcx.var_ty(*name).pretty()),
                        _ => var.pretty(),
                    }
                }));
                Doc::text(op.node.as_str())
                    .append(" ")
                    .append(vars)
                    .append(ann.pretty())
                    .append(". ")
                    .append(print(body))
            }
            ExprKind::Subst(substs, expr) => {
                let substs = substs.iter().map(|(var, value)| {
                    Doc::as_string(var.name).append(" -> ").append(print(value))
                });
                operand(expr, format, None)
                    .append("[")
                    .append(pretty_list(substs).nest(4))
                    .append("]")
            }
            ExprKind::Lit(LitKind::Infinity) if compact => Doc::text("\\infty"),
            ExprKind::Lit(LitKind::Frac(value)) if compact => {
                let doc = Doc::as_string(value.reduced());
                if matches!(format, HeyVL(_)) && self.ty == Some(TyKind::EUReal) {
                    Doc::text("cast(EUReal, ").append(doc).append(")")
                } else {
                    doc
                }
            }
            ExprKind::Lit(lit) => lit.pretty(),
        };
        res.group()
    }

    fn needs_parens(&self, format: ExprFormat, parent: Option<BinOpKind>) -> bool {
        if matches!(format, ExprFormat::Explicit) {
            return parent.is_none();
        }
        match &self.kind {
            ExprKind::Cast(inner) if matches!(format, ExprFormat::Inferred(_)) => {
                inner.needs_parens(format, parent)
            }
            ExprKind::Quant(..) => true,
            ExprKind::Binary(op, ..) => parent.is_none_or(|outer| op.node.needs_parens_in(outer)),
            // fractions are parsed as divisions
            ExprKind::Lit(LitKind::Frac(value)) => {
                !value.is_integer()
                    && parent.is_none_or(|outer| BinOpKind::Div.needs_parens_in(outer))
            }
            ExprKind::Unary(op, inner) if op.node == UnOpKind::Parens => {
                inner.needs_parens(format, parent)
            }
            ExprKind::Unary(op, _) => {
                parent.is_none()
                    && matches!(op.node, UnOpKind::Not | UnOpKind::Non | UnOpKind::Embed)
            }
            _ => false,
        }
    }
}

pub type BinOp = Spanned<BinOpKind>;

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum BinOpKind {
    /// The `+` operator (addition).
    Add,
    /// The `-` operator (subtraction).
    Sub,
    /// The `*` operator (multiplication).
    Mul,
    /// The `/` operator (divison).
    Div,
    /// The `%` operator (modulo).
    Mod,
    /// The `&&` operator (logical and).
    And,
    /// The `||` operator (logical or).
    Or,
    /// The `==` operator (equality).
    Eq,
    /// The `<` operator (less than).
    Lt,
    /// The `<=` operator (less than or equal to).
    Le,
    /// The `!=` operator (not equal to).
    Ne,
    /// The `>=` operator (greater than or equal to).
    Ge,
    /// The `>` operator (greater than).
    Gt,
    /// The `⊓` operator (infimum).
    Inf,
    /// The `⊔` operator (supremum).
    Sup,
    /// The `→` operator (implication).
    Impl,
    /// The `←` operator (co-implication).
    CoImpl,
    /// The `↘` operator (hard implication/compare).
    Compare,
    /// The `↖` operator (hard co-implication/co-compare).
    CoCompare,
}

impl BinOpKind {
    pub fn is_associative(self) -> bool {
        use BinOpKind::*;
        matches!(self, Add | Mul | And | Or | Inf | Sup)
    }

    fn as_ascii(self) -> &'static str {
        match self {
            Self::Inf => "\\cap",
            Self::Sup => "\\cup",
            Self::Impl => "==>",
            Self::CoImpl => "<==",
            _ => self.as_str(),
        }
    }

    fn needs_parens_in(self, outer: Self) -> bool {
        use BinOpKind::*;
        // omit parentheses only when both grammars agree on the grouping
        match (self, outer) {
            _ if self == outer && self.is_associative() => false,
            (Mul | Div | Mod, _) => matches!(outer, Mul | Div | Mod),
            (Add | Sub, _) => matches!(outer, Mul | Div | Mod | Add | Sub),
            (Inf | Sup, Eq | Ne | Lt | Le | Gt | Ge | And | Or)
            | (Eq | Ne | Lt | Le | Gt | Ge, And | Or)
            | (And, Or) => false,
            _ => true,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Mod => "%",
            Self::And => "&&",
            Self::Or => "||",
            Self::Eq => "==",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Ne => "!=",
            Self::Ge => ">=",
            Self::Gt => ">",
            Self::Inf => "⊓",
            Self::Sup => "⊔",
            Self::Impl => "→",
            Self::CoImpl => "←",
            Self::Compare => "↘",
            Self::CoCompare => "↖",
        }
    }
}

pub type UnOp = Spanned<UnOpKind>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnOpKind {
    /// The `!` operator (negation).
    Not,
    /// The `~` operator (dual of negation),
    Non,
    /// Boolean embedding (maps true to top in the lattice).
    Embed,
    /// Iverson bracket (maps true to 1).
    Iverson,
    /// Parentheses (just to print ASTs faithfully).
    Parens,
}

impl UnOpKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Not => "!",
            Self::Non => "~",
            Self::Embed => "?",
            Self::Iverson => "[...]",
            Self::Parens => "(...)",
        }
    }
}

pub type QuantOp = Spanned<QuantOpKind>;

/// We distinguish between four kinds of quantifiers: supremum and infimum, as
/// well as their boolean versions exists and forall. Although semantically
/// supremum and infimum are the most general and subsume the boolean
/// quantifiers, we keep track of which operator the user has entered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuantOpKind {
    /// The infimum of a set.
    Inf,
    /// The supremum of a set.
    Sup,
    /// Boolean forall (equivalent to `Inf` on the lattice of booleans).
    Forall,
    /// Boolean exists (equivalent to `Sup` on the lattice of booleans).
    Exists,
}

impl QuantOpKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            QuantOpKind::Inf => "inf",
            QuantOpKind::Sup => "sup",
            QuantOpKind::Forall => "forall",
            QuantOpKind::Exists => "exists",
        }
    }
}

/// A variable quantified by `inf`, `sup`, `forall`, or `exists`.
/// In both cases the quantifier binds the free occurrences of [`Self::name`] in its body and triggers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QuantVar {
    /// Use an existing declaration, as `havoc x` does when it generates `inf x. Q` for the postexpectation `Q`.
    Shadow(Ident),
    /// Introduce a new declaration with an explicit type, as in the source expression `inf x: UInt. Q`.
    Fresh(DeclRef<VarDecl>),
}

impl QuantVar {
    /// The identifier whose occurrences this quantifier binds.
    pub fn name(&self) -> Ident {
        match self {
            QuantVar::Shadow(ident) => *ident,
            QuantVar::Fresh(decl_ref) => decl_ref.borrow().name,
        }
    }
}

impl SimplePretty for QuantVar {
    fn pretty(&self) -> Doc {
        match self {
            QuantVar::Shadow(ident) => Doc::as_string(ident.name),
            QuantVar::Fresh(decl_ref) => {
                let decl = decl_ref.borrow();
                Doc::as_string(decl.name.name)
                    .append(Doc::text(":"))
                    .append(Doc::space())
                    .append(decl.ty.pretty())
            }
        }
    }
}

/// Annotations on quantifiers.
#[derive(Debug, Clone, Default)]
pub struct QuantAnn {
    pub triggers: ThinSlice<Trigger>,
    /// Keep MBQI enabled for Boolean quantifiers generated from quantitative bounds.
    pub mbqi: bool,
}

impl SimplePretty for QuantAnn {
    fn pretty(&self) -> Doc {
        let mut doc = Doc::nil();
        doc = doc.append(Doc::concat(self.triggers.iter().map(|trigger| {
            Doc::space()
                .append(Doc::text("@trigger("))
                .append(trigger.pretty())
                .append(Doc::text(")"))
        })));
        doc
    }
}

/// A *trigger* represents one [`z3::Pattern`] for a quantifier. Usually, it's a
/// single [`Expr`], but multiple expressions create what's called a
/// *multi-pattern*.
#[derive(Debug, Clone)]
pub struct Trigger {
    pub span: Span,
    terms: Vec<Expr>,
}

impl Trigger {
    /// Create a new trigger (multi-)pattern.
    ///
    /// Panics if the list of terms is empty.
    pub fn new(span: Span, terms: Vec<Expr>) -> Self {
        assert!(!terms.is_empty());
        Trigger { span, terms }
    }

    pub fn terms(&self) -> &[Expr] {
        &self.terms
    }

    pub fn terms_mut(&mut self) -> &mut [Expr] {
        &mut self.terms
    }
}

impl SimplePretty for Trigger {
    fn pretty(&self) -> Doc {
        pretty_list(self.terms.iter().map(SimplePretty::pretty))
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LitKind {
    /// A string literal (`"something"`).
    Str(Symbol),
    /// An unsigned integer literal (`123`).
    UInt(BigUint),
    /// A number literal represented by a fraction.
    Frac(BigRational),
    /// Infinity,
    Infinity,
    /// A boolean literal.
    Bool(bool),
}

impl LitKind {
    pub fn is_top(&self) -> bool {
        match self {
            LitKind::Infinity => true,
            LitKind::Bool(b) => *b,
            _ => false,
        }
    }

    pub fn is_bot(&self) -> bool {
        match self {
            LitKind::UInt(num) => num.is_zero(),
            LitKind::Frac(frac) => frac.is_zero(),
            LitKind::Bool(b) => !b,
            _ => false,
        }
    }

    /// If this value can be cast into an extended unsigned real (i.e. `UInt`,
    /// `Frac`, or `Infinity`), return the corresponding value. Otherwise,
    /// return `None`.
    pub fn as_eureal(&self) -> Option<ConcreteEUReal> {
        match self {
            LitKind::UInt(value) => Some(ConcreteEUReal::Real(BigRational::from_integer(
                BigInt::from(value.clone()),
            ))),
            LitKind::Frac(frac) => Some(ConcreteEUReal::Real(frac.clone())),
            LitKind::Infinity => Some(ConcreteEUReal::Infinity),
            _ => None,
        }
    }
}

impl fmt::Display for LitKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LitKind::Str(symbol) => f.write_fmt(format_args!("\"{symbol}\"")),
            LitKind::UInt(num) => num.fmt(f),
            LitKind::Frac(frac) => frac.fmt(f),
            LitKind::Infinity => f.write_str("∞"),
            LitKind::Bool(b) => b.fmt(f),
        }
    }
}

impl SimplePretty for LitKind {
    fn pretty(&self) -> Doc {
        Doc::as_string(self)
    }
}

/// Utility struct to quickly build expressions for program transformations.
#[derive(Clone, Copy)]
pub struct ExprBuilder {
    span: Span,
}

impl ExprBuilder {
    pub fn new(span: Span) -> Self {
        ExprBuilder { span }
    }

    pub fn var(&self, ident: Ident, tcx: &TyCtx) -> Expr {
        self.var_ty(ident, tcx.var_ty(ident))
    }

    pub fn var_ty(&self, ident: Ident, ty: TyKind) -> Expr {
        Shared::new(ExprData {
            kind: ExprKind::Var(ident),
            ty: Some(ty),
            span: self.span,
        })
    }

    pub fn call(&self, ident: Ident, args: impl IntoIterator<Item = Expr>, tcx: &TyCtx) -> Expr {
        let decl = tcx.get(ident).unwrap();
        let ty = match decl.as_ref() {
            DeclKind::FuncDecl(func_ref) => Some(func_ref.borrow().output.clone()),
            DeclKind::ProcDecl(_) => None,
            _ => panic!("expected variable declaration"),
        };
        Shared::new(ExprData {
            kind: ExprKind::Call(ident, args.into_iter().collect()),
            ty,
            span: self.span,
        })
    }

    pub fn ite(&self, ty: Option<TyKind>, cond: Expr, lhs: Expr, rhs: Expr) -> Expr {
        Shared::new(ExprData {
            kind: ExprKind::Ite(cond, lhs, rhs),
            ty,
            span: self.span,
        })
    }

    pub fn binary(&self, kind: BinOpKind, ty: Option<TyKind>, a: Expr, b: Expr) -> Expr {
        Shared::new(ExprData {
            kind: ExprKind::Binary(Spanned::new(self.span, kind), a, b),
            ty,
            span: self.span,
        })
    }

    pub fn unary(&self, kind: UnOpKind, ty: Option<TyKind>, operand: Expr) -> Expr {
        Shared::new(ExprData {
            kind: ExprKind::Unary(Spanned::new(self.span, kind), operand),
            ty,
            span: self.span,
        })
    }

    pub fn and(&self, lhs: Expr, rhs: Expr) -> Expr {
        self.binary(BinOpKind::And, Some(TyKind::Bool), lhs, rhs)
    }

    pub fn or(&self, lhs: Expr, rhs: Expr) -> Expr {
        self.binary(BinOpKind::Or, Some(TyKind::Bool), lhs, rhs)
    }

    pub fn implies(&self, lhs: Expr, rhs: Expr) -> Expr {
        debug_assert_eq!(lhs.ty, rhs.ty);
        self.binary(BinOpKind::Impl, lhs.ty.clone(), lhs, rhs)
    }

    pub fn eq(&self, lhs: Expr, rhs: Expr) -> Expr {
        self.binary(BinOpKind::Eq, Some(TyKind::Bool), lhs, rhs)
    }

    pub fn lt(&self, lhs: Expr, rhs: Expr) -> Expr {
        self.binary(BinOpKind::Lt, Some(TyKind::Bool), lhs, rhs)
    }

    pub fn le(&self, lhs: Expr, rhs: Expr) -> Expr {
        self.binary(BinOpKind::Le, Some(TyKind::Bool), lhs, rhs)
    }

    pub fn gt(&self, lhs: Expr, rhs: Expr) -> Expr {
        self.binary(BinOpKind::Gt, Some(TyKind::Bool), lhs, rhs)
    }

    pub fn not(&self, operand: Expr) -> Expr {
        self.unary(UnOpKind::Not, operand.ty.clone(), operand)
    }

    pub fn embed(&self, ty: TyKind, operand: Expr) -> Expr {
        self.unary(UnOpKind::Embed, Some(ty), operand)
    }

    pub fn iverson(&self, operand: Expr) -> Expr {
        self.unary(UnOpKind::Iverson, Some(TyKind::EUReal), operand)
    }

    pub fn cast(&self, ty: TyKind, operand: Expr) -> Expr {
        let cast_not_needed = operand
            .ty
            .as_ref()
            .is_some_and(|operand_ty| operand_ty == &ty);
        if cast_not_needed {
            return operand;
        }
        Shared::new(ExprData {
            kind: ExprKind::Cast(operand),
            ty: Some(ty),
            span: self.span,
        })
    }

    pub fn quant(
        &self,
        kind: QuantOpKind,
        idents: impl IntoIterator<Item = Ident>,
        operand: Expr,
    ) -> Expr {
        let vars = idents.into_iter().map(QuantVar::Shadow).collect();
        self.quant_with_ann(kind, vars, QuantAnn::default(), operand)
    }

    /// Quantify an expression with the given bindings and annotations.
    pub fn quant_with_ann(
        &self,
        kind: QuantOpKind,
        vars: Vec<QuantVar>,
        ann: QuantAnn,
        operand: Expr,
    ) -> Expr {
        let ty = operand.ty.clone();
        Shared::new(ExprData {
            kind: ExprKind::Quant(Spanned::new(self.span, kind), vars, ann, operand),
            ty,
            span: self.span,
        })
    }

    /// Apply a simultaneous substitution with distinct left-hand sides.
    pub fn subst(&self, expr: Expr, substs: impl IntoIterator<Item = (Ident, Expr)>) -> Expr {
        let substs: SmallVec<_> = substs.into_iter().collect();
        if substs.is_empty() {
            return expr;
        }
        debug_assert!(substs.iter().map(|(var, _)| var).all_unique());
        Shared::new(ExprData {
            ty: expr.ty.clone(),
            kind: ExprKind::Subst(substs, expr),
            span: self.span,
        })
    }

    pub fn subst_by(
        &self,
        expr: Expr,
        idents: impl IntoIterator<Item = Ident>,
        mut subst: impl FnMut(Ident) -> Expr,
    ) -> Expr {
        self.subst(expr, idents.into_iter().map(|ident| (ident, subst(ident))))
    }

    pub fn literal(&self, lit: LitKind, tcx: &TyCtx) -> Expr {
        let ty = Some(tcx.lit_ty(&lit));
        Shared::new(ExprData {
            kind: ExprKind::Lit(lit),
            ty,
            span: self.span,
        })
    }

    pub fn bool_lit(&self, value: bool) -> Expr {
        Shared::new(ExprData {
            kind: ExprKind::Lit(LitKind::Bool(value)),
            ty: Some(TyKind::Bool),
            span: self.span,
        })
    }

    pub fn uint(&self, value: u128) -> Expr {
        self.big_uint(value.into())
    }

    pub fn big_uint(&self, value: BigUint) -> Expr {
        Shared::new(ExprData {
            kind: ExprKind::Lit(LitKind::UInt(value)),
            ty: Some(TyKind::UInt),
            span: self.span,
        })
    }

    /// Return the top element for this type. Panics if there is none.
    pub fn top_lit(&self, ty: &TyKind) -> Expr {
        match ty {
            TyKind::Bool => self.bool_lit(true),
            TyKind::EUReal => self.infinity_lit(),
            _ => panic!("type {ty} has no top element"),
        }
    }

    /// Return the bottom element for this type. Panics if there is none.
    pub fn bot_lit(&self, ty: &TyKind) -> Expr {
        match ty {
            TyKind::Bool => self.bool_lit(false),
            TyKind::UInt => self.uint(0),
            TyKind::UReal => Expr::new(ExprData {
                kind: ExprKind::Cast(self.uint(0)),
                ty: Some(TyKind::UReal),
                span: self.span,
            }),
            TyKind::EUReal => Expr::new(ExprData {
                kind: ExprKind::Cast(self.uint(0)),
                ty: Some(TyKind::EUReal),
                span: self.span,
            }),
            _ => panic!("type {ty} has no bottom element"),
        }
    }

    /// Return the zero element for this type. Panics if there is none.
    pub fn zero_lit(&self, ty: &TyKind) -> Expr {
        match ty {
            TyKind::Bool | TyKind::UInt | TyKind::UReal | TyKind::EUReal => self.bot_lit(ty),
            TyKind::Int => self.cast(TyKind::Int, self.uint(0)),
            TyKind::Real => self.cast(TyKind::Real, self.uint(0)),
            _ => panic!("type {ty} has no zero element"),
        }
    }

    /// Return the multiplicative identity for this type. Panics if there is none.
    pub fn one_lit(&self, ty: &TyKind) -> Expr {
        match ty {
            TyKind::Bool => self.bool_lit(true),
            TyKind::UInt => self.uint(1),
            TyKind::UReal => self.cast(TyKind::UReal, self.uint(1)),
            TyKind::EUReal => self.cast(TyKind::EUReal, self.uint(1)),
            TyKind::Int => self.cast(TyKind::Int, self.uint(1)),
            TyKind::Real => self.cast(
                TyKind::Real,
                Shared::new(ExprData {
                    kind: ExprKind::Lit(LitKind::Frac(BigRational::one())),
                    ty: Some(TyKind::Real),
                    span: self.span,
                }),
            ),
            _ => panic!("type {ty} has no `one` element"),
        }
    }

    pub fn infinity_lit(&self) -> Expr {
        Shared::new(ExprData {
            kind: ExprKind::Lit(LitKind::Infinity),
            ty: Some(TyKind::EUReal),
            span: self.span,
        })
    }

    pub fn frac_lit(&self, value: BigRational) -> Expr {
        Shared::new(ExprData {
            kind: ExprKind::Lit(LitKind::Frac(value)),
            ty: Some(TyKind::EUReal),
            span: self.span,
        })
    }
}

#[cfg(test)]
mod test {
    use crate::{ast::FileId, front::parser, pretty::pretty_string};

    #[test]
    fn quantifier_children_include_trigger_terms() {
        let expr = parser::parse_expr(
            FileId::DUMMY,
            "forall x: UInt @trigger(f(x), g(x)) @trigger(h(x)). true",
        )
        .unwrap();
        let children: Vec<_> = expr.children().into_iter().map(pretty_string).collect();
        assert_eq!(children, ["f(x)", "g(x)", "h(x)", "true"]);
    }

    #[test]
    fn format_expr() {
        let expr = parser::parse_expr(FileId::DUMMY, "x + y * 17").unwrap();
        let text = pretty_string(&expr);
        assert_eq!(text, "(x + (y * 17))");
    }
}
