//! Built-in procedures for probability distributions.

use std::{any::Any, fmt, rc::Rc};

use num::{
    integer::binomial, iter::range_inclusive, rational::Ratio, traits::Pow, BigInt, BigUint,
    CheckedSub, One, Zero,
};
use tracing::instrument;

use crate::{
    ast::{
        visit::VisitorMut, BinOpKind, DeclKind, Expr, ExprBuilder, ExprKind, Files, Ident, LitKind,
        ProcDecl, SourceFilePath, Span, TyKind,
    },
    front::parser,
    front::resolve::Resolve,
    front::tycheck::{Tycheck, TycheckError},
    tyctx::TyCtx,
};

use super::ProcIntrin;

pub type CallDistFn = Box<dyn Fn(&[Expr], ExprBuilder) -> Dist>;

/// Implementation for a distribution proc.
pub struct DistributionProc {
    decl: ProcDecl,
    pub apply: CallDistFn,
}

impl DistributionProc {
    fn new_symbolic(files: &mut Files, tcx: &mut TyCtx, decl: &str, apply: CallDistFn) -> Self {
        let proc_decl = parse_bare_proc_decl(files, decl, tcx);
        DistributionProc {
            decl: proc_decl,
            apply,
        }
    }

    fn new_literal_only(files: &mut Files, tcx: &mut TyCtx, decl: &str, apply: CallDistFn) -> Self {
        let mut proc_decl = parse_bare_proc_decl(files, decl, tcx);
        for param in proc_decl.params_iter_mut() {
            param.literal_only = true;
        }
        DistributionProc {
            decl: proc_decl,
            apply,
        }
    }
}

fn parse_bare_proc_decl(files: &mut Files, decl: &str, tcx: &mut TyCtx) -> ProcDecl {
    // create the file
    let file = files.add(SourceFilePath::Builtin, decl.to_string());

    // parse the declaration
    let mut decl = parser::parse_bare_decl(file).unwrap();

    // resolve all identifiers
    let mut resolve = Resolve::new(tcx);
    // we need to declare this ProcDecl temporarily (to replace TyKind::Unresolved by the resolved type)
    resolve.declare(decl.clone()).unwrap();
    resolve.visit_decl(&mut decl).unwrap();
    // now remove the ProcDecl
    tcx.undeclare(decl.name());

    // extract the ProcDecl from the Decl. We do `try_unwrap` because we're
    // now the only owner of the ProcDecl.
    if let DeclKind::ProcDecl(proc_decl) = decl {
        proc_decl.try_unwrap().unwrap()
    } else {
        unreachable!()
    }
}

impl fmt::Debug for DistributionProc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DistProc")
            .field("decl", &self.decl)
            .field("vcgen_fn", &"<omitted>")
            .finish()
    }
}

impl ProcIntrin for DistributionProc {
    fn name(&self) -> Ident {
        self.decl.name
    }

    fn tycheck(
        &self,
        tycheck: &mut Tycheck<'_>,
        call_span: Span,
        args: &mut [Expr],
    ) -> Result<TyKind, TycheckError> {
        let ty = tycheck.check_proc_call(call_span, &self.decl, args)?;
        if self.name().name.eq("binom") {
            let [_, pa, pb] = uint_args(args);
            if pa.is_zero() && pb.is_zero() {
                return Err(TycheckError::InvalidArgument {
                    span: call_span,
                    message: "binom requires pa + pb > 0",
                });
            }
        }
        if self.name().name.eq("hyper") {
            let [population, successes, draws] = uint_args(args);
            if successes.max(draws) > population {
                return Err(TycheckError::InvalidArgument {
                    span: call_span,
                    message: "hyper requires k <= pN and pn <= pN",
                });
            }
        }
        Ok(ty)
    }

    fn vcgen(&self, builder: ExprBuilder, args: &[Expr], lhses: &[Ident], post: Expr) -> Expr {
        let lhs = if let [lhs] = lhses {
            *lhs
        } else {
            panic!("unexpected number of lhses")
        };
        let dist = (self.apply)(args, builder);
        dist.expectation(lhs, &post, builder)
    }

    fn as_any_rc(self: Rc<Self>) -> Rc<dyn Any> {
        self
    }
}

/// Add all built-in distributions as globals into the [`TyCtx`].
#[instrument(skip(files, tcx))]
pub fn init_distributions(files: &mut Files, tcx: &mut TyCtx) {
    let ber = DistributionProc::new_literal_only(
        files,
        tcx,
        "proc ber(pa: UInt, pb: UInt) -> (r: Bool)",
        Box::new(|args, builder| {
            let [pa, pb] = uint_args(args);
            Dist::ber(pa, pb, builder)
        }),
    );
    tcx.add_global(ber.name());
    tcx.declare(DeclKind::ProcIntrin(Rc::new(ber)));

    let flip = DistributionProc::new_symbolic(
        files,
        tcx,
        "proc flip(p: UReal) -> (r: Bool)",
        Box::new(|args, builder| {
            let [p] = args else { unreachable!() };
            Dist::flip(p.clone(), builder)
        }),
    );
    tcx.add_global(flip.name());
    tcx.declare(DeclKind::ProcIntrin(Rc::new(flip)));

    let unif = DistributionProc::new_literal_only(
        files,
        tcx,
        "proc unif(a: UInt, b: UInt) -> (r: UInt)",
        Box::new(|args, builder| {
            let [a, b] = uint_args(args);
            Dist::unif(a, b, builder)
        }),
    );
    tcx.add_global(unif.name());
    tcx.declare(DeclKind::ProcIntrin(Rc::new(unif)));

    let binom = DistributionProc::new_literal_only(
        files,
        tcx,
        "proc binom(n: UInt, pa: UInt, pb: UInt) -> (r: UInt)",
        Box::new(|args, builder| {
            let [n, pa, pb] = uint_args(args);
            Dist::binom(n, pa, pb, builder)
        }),
    );
    tcx.add_global(binom.name());
    tcx.declare(DeclKind::ProcIntrin(Rc::new(binom)));

    let hyper = DistributionProc::new_literal_only(
        files,
        tcx,
        "proc hyper(pN: UInt, k: UInt, pn: UInt) -> (r: UInt)",
        Box::new(|args, builder| {
            let [population, successes, draws] = uint_args(args);
            Dist::hyper(population, successes, draws, builder)
        }),
    );
    tcx.add_global(hyper.name());
    tcx.declare(DeclKind::ProcIntrin(Rc::new(hyper)));
}

fn lit_uint(expr: &Expr) -> &BigUint {
    if let ExprKind::Lit(lit) = &expr.kind {
        if let LitKind::UInt(value) = &lit.node {
            return value;
        }
    };
    unreachable!()
}

fn uint_args<const N: usize>(args: &[Expr]) -> [&BigUint; N] {
    let args: &[Expr; N] = args.try_into().unwrap();
    args.each_ref().map(lit_uint)
}

fn choose(n: &BigUint, k: &BigUint) -> BigUint {
    binomial(n.clone(), k.clone())
}

/// We represent a distribution as a list of (prob, value) entries.
#[derive(Debug)]
pub struct Dist(pub Vec<(Expr, Expr)>);

impl Dist {
    fn from_odds(iter: impl IntoIterator<Item = (BigUint, Expr)>, builder: ExprBuilder) -> Self {
        let pairs: Vec<_> = iter.into_iter().collect();
        let total = BigInt::from(pairs.iter().map(|(odds, _)| odds).sum::<BigUint>());
        let dist = pairs
            .into_iter()
            .map(|(odds, value)| {
                let probability = Ratio::new(odds.into(), total.clone());
                (builder.frac_lit(probability), value)
            })
            .collect();
        Dist(dist)
    }

    fn from_uint_range(
        first: BigUint,
        last: &BigUint,
        builder: ExprBuilder,
        weight: impl Fn(&BigUint) -> BigUint,
    ) -> Self {
        let outcomes = range_inclusive(first, last.clone())
            .map(|value| (weight(&value), builder.big_uint(value)));
        Self::from_odds(outcomes, builder)
    }

    /// Create a new bernoulli distribution given a pair of odds.
    fn ber(pa: &BigUint, pb: &BigUint, builder: ExprBuilder) -> Dist {
        let one = builder.bool_lit(true);
        let zero = builder.bool_lit(false);
        Dist::from_odds([(pa.clone(), one), (pb.clone(), zero)], builder)
    }

    /// Create a new bernoulli distribution given a probability for choice `true`.
    fn flip(p: Expr, builder: ExprBuilder) -> Dist {
        let pb = builder.binary(
            BinOpKind::Sub,
            Some(TyKind::UReal),
            builder.cast(TyKind::UReal, builder.uint(1)),
            p.clone(),
        );
        let p = builder.cast(TyKind::EUReal, p);
        let pb = builder.cast(TyKind::EUReal, pb);
        let one = builder.bool_lit(true);
        let zero = builder.bool_lit(false);
        Dist(vec![(p, one), (pb, zero)])
    }

    /// Create a new uniform distribution with the given bounds.
    fn unif(a: &BigUint, b: &BigUint, builder: ExprBuilder) -> Dist {
        Self::from_uint_range(a.clone(), b, builder, |_| BigUint::one())
    }

    /// Create a new binomial distribution with the given parameters.
    fn binom(n: &BigUint, pa: &BigUint, pb: &BigUint, builder: ExprBuilder) -> Dist {
        Self::from_uint_range(BigUint::zero(), n, builder, |k| {
            choose(n, k) * Pow::pow(pa, k) * Pow::pow(pb, n - k)
        })
    }

    /// Create a new hypergeometric distribution with the given parameters.
    fn hyper(
        population: &BigUint,
        successes: &BigUint,
        draws: &BigUint,
        builder: ExprBuilder,
    ) -> Dist {
        let failures = population - successes;
        let first = draws.checked_sub(&failures).unwrap_or_default();
        let last = draws.min(successes);
        Self::from_uint_range(first, last, builder, |k| {
            choose(successes, k) * choose(&failures, &(draws - k))
        })
    }

    /// Compute the expected value of the given expression `expr` by
    /// substituting `ident` with all possible values in this distribution. Each
    /// expression with the substitution is weighted by its probability and the
    /// result of this function is the sum over all these weighted expressions.
    fn expectation(self, ident: Ident, expr: &Expr, builder: ExprBuilder) -> Expr {
        self.0
            .into_iter()
            .map(|(prob, val)| {
                let subst = builder.subst(expr.clone(), [(ident, val)]);
                let ty = prob.ty.clone();
                builder.binary(BinOpKind::Mul, ty, prob, subst)
            })
            .reduce(|a, b| {
                let ty = a.ty.clone();
                builder.binary(BinOpKind::Add, ty, a, b)
            })
            .unwrap()
    }
}
