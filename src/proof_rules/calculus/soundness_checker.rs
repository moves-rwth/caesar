use std::{fmt, ops::BitAnd};

use ariadne::ReportKind;
use itertools::Itertools;

use crate::{
    ast::{Diagnostic, Direction, Label, Span},
    intrinsic::annotations::Calculus,
};

#[derive(Debug, Clone)]
pub enum StmtKindName {
    Stmt,
    Loop,
    Call(Direction),
}

impl fmt::Display for StmtKindName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StmtKindName::Stmt => write!(f, "statement"),
            StmtKindName::Loop => write!(f, "loop"),
            StmtKindName::Call(direction) => f.write_str(direction.map("proc call", "coproc call")),
        }
    }
}

#[derive(Debug, Clone)]
pub struct ApproximationRecord {
    pub span: Span,
    pub stmt_kind: StmtKindName,
    pub kind: ApproximationKind,
}

pub type ApproximationList = Vec<ApproximationRecord>;

#[derive(Debug, Clone)]
pub struct ProcSoundness {
    direction: Direction,
    approx: ApproximationKind,
    approximations: ApproximationList,
    calculus: Option<Calculus>,
}

impl ProcSoundness {
    /// Compute soundness from approximations, calculus, and direction.
    pub fn new(
        direction: Direction,
        approximations: ApproximationList,
        calculus: Option<Calculus>,
    ) -> Self {
        let approx = ApproximationKind::infimum(&approximations);
        Self {
            direction,
            approx,
            approximations,
            calculus,
        }
    }

    /// A proof must establish a bound in the direction claimed by the procedure.
    pub fn sound_proofs(&self) -> bool {
        self.approx.supports(self.direction)
    }

    /// A counterexample must violate the claim even with the opposite bound.
    pub fn sound_refutations(&self) -> bool {
        self.approx.supports(self.direction.toggle())
    }

    /// Generate diagnostic labels for all approximating statements in the procedure.
    fn diagnostic_labels(&self) -> Vec<Label> {
        self.approximations
            .iter()
            .filter(|approx| approx.kind != ApproximationKind::EXACT)
            .map(|approx| {
                let msg = match (self.calculus, approx.kind) {
                    (Some(c), ApproximationKind::OVER) => format!(
                        "For this {} S, {c} is over-approximated i.e., vc[S] ≥ {c}[S]",
                        approx.stmt_kind
                    ),
                    (Some(c), ApproximationKind::UNDER) => format!(
                        "For this {} S, {c} is under-approximated i.e., vc[S] ≤ {c}[S]",
                        approx.stmt_kind
                    ),
                    _ => format!(
                        "This {} is an {} of the real program behavior",
                        approx.stmt_kind, approx.kind
                    ),
                };
                Label::new(approx.span).with_message(msg)
            })
            .collect_vec()
    }

    pub fn unsound_diagnostic(&self, span: Span) -> Diagnostic {
        Diagnostic::new(ReportKind::Error, span)
            .with_message("Unsound verification")
            .with_note(format!(
                "This {} cannot establish the {} bound claimed by the {}.",
                self.approx,
                self.direction.map("lower", "upper"),
                self.direction.map("proc", "coproc")
            ))
            .with_labels(self.diagnostic_labels())
    }
}

/// The approximation relationship between vc semantics and original program semantics.
///
/// The two boolean fields `under` and `over` track whether the vc under- and/or over-approximates
/// the original semantics. See the constants [`EXACT`][Self::EXACT], [`UNDER`][Self::UNDER],
/// [`OVER`][Self::OVER], and [`UNKNOWN`][Self::UNKNOWN] for the four possible combinations.
///
/// Approximations arise from loop annotations, modular procedure calls, and negations.
/// The loop rule uses the same fixed-point semantics for its encoding and its bound.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ApproximationKind {
    /// True if the vc semantics under-approximates the original program semantics.
    under: bool,
    /// True if the vc semantics over-approximates the original program semantics.
    over: bool,
}

impl BitAnd for ApproximationKind {
    type Output = ApproximationKind;

    // This corresponds to infimum in the lattice of approximations
    fn bitand(self, rhs: Self) -> Self::Output {
        ApproximationKind {
            under: self.under && rhs.under,
            over: self.over && rhs.over,
        }
    }
}

impl ApproximationKind {
    /// A lower bound under-approximates the transformer, an upper bound over-approximates it.
    pub fn from_direction(direction: Direction) -> Self {
        direction.map(Self::UNDER, Self::OVER)
    }

    fn supports(self, direction: Direction) -> bool {
        direction.map(self.under, self.over)
    }

    /// Greatest lower bound of a list of approximation kinds. Returns [`EXACT`][Self::EXACT] for an empty list.
    pub fn infimum(approximations: &[ApproximationRecord]) -> Self {
        approximations
            .iter()
            .fold(Self::EXACT, |acc, entry| acc & entry.kind)
    }

    /// vc exactly matches the original semantics (both under- and over-approximating).
    pub const EXACT: Self = Self {
        under: true,
        over: true,
    };
    /// vc under-approximates the original semantics (vc[S] ≤ semantics[S]).
    pub const UNDER: Self = Self {
        under: true,
        over: false,
    };
    /// vc over-approximates the original semantics (vc[S] ≥ semantics[S]).
    pub const OVER: Self = Self {
        under: false,
        over: true,
    };
    /// vc neither under- nor over-approximates the original semantics.
    pub const UNKNOWN: Self = Self {
        under: false,
        over: false,
    };
}

impl fmt::Display for ApproximationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ApproximationKind::EXACT => write!(f, "exact approximation"),
            ApproximationKind::UNDER => write!(f, "under-approximation"),
            ApproximationKind::OVER => write!(f, "over-approximation"),
            ApproximationKind::UNKNOWN => write!(f, "unknown approximation"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Span;

    fn r(kind: ApproximationKind) -> ApproximationRecord {
        ApproximationRecord {
            span: Span::dummy_span(),
            stmt_kind: StmtKindName::Loop,
            kind,
        }
    }

    #[test]
    fn test_infimum() {
        use ApproximationKind as A;
        assert_eq!(A::infimum(&[]), A::EXACT);
        assert_eq!(A::infimum(&[r(A::OVER)]), A::OVER);
        assert_eq!(A::infimum(&[r(A::OVER), r(A::UNDER)]), A::UNKNOWN);
        assert_eq!(A::infimum(&[r(A::EXACT), r(A::OVER)]), A::OVER);
    }
}
