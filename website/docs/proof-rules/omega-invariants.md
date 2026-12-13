---
description: Omega-invariants for bounds on loop expectations.
sidebar_position: 4
---

# ω-Invariants

```mdx-code-block
import Citation from '@site/src/components/Citation';
import ProofRuleGuarantee from '@site/src/components/ProofRuleGuarantee';
import ExampleSources from '@site/src/heyvl-examples/ExampleSources';
import firstHeadsSource from '@site/../tests/loop-rules/omega_invariants/first-heads.heyvl?raw';
import firstHeadsDownload from '@site/../tests/loop-rules/omega_invariants/first-heads.heyvl?download';
import countdownSource from '@site/../tests/loop-rules/omega_invariants/classical-variant.heyvl?raw';
import countdownDownload from '@site/../tests/loop-rules/omega_invariants/classical-variant.heyvl?download';
import {references as sources} from '@site/src/data/references';

export const references = {
  kaminski: {
    ...sources.kaminski2019,
    href: "https://publications.rwth-aachen.de/record/755408/files/755408.pdf#page=122",
  },
};
```

<ProofRuleGuarantee rule="omega" />

An *ω-invariant* is a family of expectations $I_0,I_1,\ldots$ used to prove a bound on a `while` loop by induction on its finite unfoldings.
For a loop with guard $G$, body $B$, and postexpectation $f$, one unfolding under `wp` is given by

$$
    \Phi_f(X)=[G]\cdot\mathrm{wp}\llbracket B\rrbracket(X)+[\neg G]\cdot f.
$$

To prove a lower bound on the loop's weakest preexpectation, establish the base case and induction step of the following rule.

$$
    \frac{
        \underbrace{I_0 \sqsubseteq \Phi_f(0)}_{\text{base case}}
        \qquad
        \underbrace{\forall n\in\mathbb N.\quad I_{n+1} \sqsubseteq \Phi_f(I_n)}_{\text{induction step}}
    }{
        \displaystyle\sup_{n\in\mathbb N} I_n
            \sqsubseteq \mathrm{wp}\llbracket \texttt{while }G\texttt{ \{}\,B\,\texttt{\}} \rrbracket(f)
    }
$$

The premises ensure that $I_n$ is a lower bound on $\Phi_f^{\,n+1}(0)$, the result of unfolding the loop $n+1$ times from $0$.
The same rule applies to `ert`, and the dual rule proves upper bounds for `wlp` and `uwlp` <Citation {...references.kaminski} locator="Definition 5.3" />.

## Usage

Place `@omega_invariant(n, I)` immediately before the loop and annotate the procedure with the intended [calculus](./approximations#calculus-annotations).
The expression `I` defines $I_n$ in terms of the program state and the index `n` of type `UInt`.

### Flipping a Coin Until Heads {#first-heads}

The loop below flips a fair coin until it sees heads.
To prove that it terminates with probability one, we use `@wp` with `post 1`, so that each terminating run contributes $1$ and each nonterminating run contributes $0$.

```mdx-code-block
<ExampleSources exampleId="geometric-loop" sources={[{
  variantId: 'omega-invariant', code: firstHeadsSource, downloadUrl: firstHeadsDownload,
}]} />
```

While `heads` is false, the probability of seeing heads within $n$ coin flips is $1-2^{-n}$.
The invariant uses the simpler lower bound $n/(n+1)$.
For $n=0$ this bound is zero.
With $n+1$ coin flips available, heads on the first flip guarantees termination and tails leaves $n$ coin flips, so the induction step is

$$
    \frac{n+1}{n+2}
    \leq \frac12\cdot 1 + \frac12\cdot\frac{n}{n+1}.
$$

At loop entry, $I_k=k/(k+1)$ gives the lower bound in the procedure's precondition.
Caesar verifies this bound for every $k\in\mathbb N$.
Since $\sup_{k\in\mathbb N} k/(k+1)=1$, the loop terminates almost surely.

### Total Correctness with a Loop Variant {#classical-loop-variants}

For a loop with guard $G$, the [while rule for total correctness in Hoare logic](https://en.wikipedia.org/wiki/Hoare_logic#While_rule_for_total_correctness) uses a Boolean invariant $P$ and a natural-number variant $V$.
If an iteration starts with $P$ true and $V=n$, the body must terminate with $P$ still true and $V<n$.

$$
\frac{
    \forall n\in\mathbb N.\quad
    \{P\land G\land V=n\}\ B\ \{P\land V<n\}
}{
    \{P\}\ \texttt{while }G\texttt{ \{}\,B\,\texttt{\}}\ \{P\land\neg G\}
}
\; (\mathrm{while}_{\mathrm{tot}})
$$

If $P$ holds initially and $V=m$, the loop can execute at most $m$ iterations because each iteration decreases $V$ by at least one.
The loop therefore exits in a state satisfying $P\land\neg G$.

In HeyVL, `@omega_invariant(n, [P && V <= n])` expresses this rule under `@wp`.
For every bound $n$ on the old value of $V$, the body must establish $V<n$.

For example, the countdown below must terminate with `x == stop` whenever `start >= stop`.

```mdx-code-block
<ExampleSources exampleId="classical-loop-variant" sources={[{
  variantId: 'countdown', title: 'Countdown with an ω-invariant', code: countdownSource, downloadUrl: countdownDownload,
  end: '\n\n@wp\nproc countdown_by_hand', highlight: '7',
}]} />
```

Each iteration decrements the variant `x`.
The guard `x > stop` ensures that the decrement preserves the invariant `x >= stop`.
At exit, `x <= stop` and the invariant give `x == stop`.

For a probabilistic loop, this variant proof requires each iteration to terminate with probability one in a state where $P$ holds and $V$ has decreased.
The [fair-coin loop](#first-heads) fails this premise because tails leaves the state unchanged.
Caesar's [almost-sure termination rule (`@ast`)](./ast.md#new-proof-rule) applies there with the variant `ite(heads, 0, 1)`, which stays at $1$ on tails and drops to $0$ on heads.

<details>
<summary>Derivation of the Loop-Variant Rule</summary>

For a non-probabilistic body $B$, let $I_n=[P\land V\leq n]$, $I_{-1}=0$, and $f=[P\land\neg G]$.
Because $V$ takes values in $\mathbb N$, the loop-entry bound is

$$
    \sup_{n\in\mathbb N} I_n
    = [\exists n\in\mathbb N.\ P\land V\leq n]
    = [P].
$$

The exit obligation holds since $[\neg G]\cdot I_n=[P\land\neg G\land V\leq n]\sqsubseteq f$.
For the body, $I_{-1}=0=[P\land V<0]$ and $I_n=[P\land V<n+1]$, so

$$
\begin{aligned}
 &\quad \forall n\in\mathbb N.\ I_n\sqsubseteq\Phi_f(I_{n-1})\\
 \iff{} &\quad \forall n\in\mathbb N.\
     [P\land G\land V\leq n]\sqsubseteq\mathrm{wp}\llbracket B\rrbracket([P\land V<n])\\
 \iff{} &\quad \forall n\in\mathbb N.\
     \{P\land G\land V\leq n\}\ B\ \{P\land V<n\}\\
 \iff{} &\quad \forall n\in\mathbb N.\
     \{P\land G\land V=n\}\ B\ \{P\land V<n\}.
\end{aligned}
$$

For variant values $v$ before and $v'$ after the body, the last equivalence uses

$$
    \bigl(\forall n\in\mathbb N.\ v\leq n \implies v'<n\bigr)
    \iff v'<v.
$$

</details>

<details>
<summary>Countdown with an Explicit Variant Check</summary>

For the countdown, it suffices to check the tightest bound on `x`.
The hand-written proof saves `x` in `n` before the decrement and asserts `x < n` afterward.

```mdx-code-block
<ExampleSources exampleId="classical-loop-variant" sources={[{
  variantId: 'countdown', title: 'Countdown with an explicit variant check', code: countdownSource, downloadUrl: countdownDownload,
  start: '    // sup n: UInt.', end: '\n}', highlight: '3,6,8,10',
}]} />
```

</details>

## Soundness

The *terminator* is the postexpectation of the loop body in the base case.
With `@omega_invariant(n, I)`, Caesar always chooses a sound terminator for the selected loop semantics.
In `@omega_invariant(n, I, terminator)`, you supply the terminator as an `EUReal` expression.
The annotation binds `n` only in `I`.

For a [compatible loop body](./approximations#proof-rule-approximations), the following choices are sound.

- For `@wp` and `@ert`, use a lower bound on the least fixed point.
  The default `0` is sound because expectations are nonnegative.
  Caesar can verify a lower bound in a `proc` or refute an upper bound in a `coproc`.
- For `@wlp` and `@uwlp`, use an upper bound on the greatest fixed point.
  The default is the largest expectation in each calculus, `1` for `@wlp` and `\infty` for `@uwlp`.
  Caesar can verify an upper bound in a `coproc` or refute a lower bound in a `proc`.

If you supply an expression other than the default literal, Caesar warns and uses your expression in the base case.
You must establish the corresponding bound separately before you can use the result to verify or refute the specification.

Without a [calculus annotation](./approximations#calculus-annotations), Caesar infers the loop semantics as for [loop unrolling](./unrolling#usage).

## Internal Details

### HeyVL Encoding

For `wp` and `ert`, Caesar replaces `@omega_invariant(n, I) while G { Body }` with the following block.
Here `I(n)` denotes the invariant at index `n`.

```heyvl
assert sup n: UInt. I(n)       // bound in the loop-entry state
havoc modified_vars, n
validate
assume I(n)
if G {
    Body
    assert ite(n == 0, terminator, I(n - 1))
    assume 0
} else {}
```

The first assertion checks the bound in the loop-entry state.
After `havoc`, Caesar checks one iteration for an arbitrary index `n` and arbitrary values of the variables the loop modifies.
If the guard holds, the body must establish the terminator for $n=0$ or $I_{n-1}$ for $n>0$.
If the guard is false, $I_n$ must bound the loop's postexpectation $f$ from below.
For `wlp` and `uwlp`, the dual encoding starts with `coassert inf n: UInt. I(n)` and uses `cohavoc`, `covalidate`, and `coassume I(n)` at the loop head.
After the body, it checks `coassert ite(n == 0, terminator, I(n - 1))` followed by `coassume \infty`.

[Error slicing](../caesar/slicing.md#slicing-for-errors) can point to the loop-entry assertion or to the inductivity check.
If an inductivity failure depends on the index, the counter-example shows its value under `bound variables`.
With `--slice-verify`, Caesar can also identify an unnecessary invariant assumption or a `while` that could be an `if`.

### Verification Pre-Expectation Semantics

Let $C$ be `@omega_invariant(n, I) while G { Body }`, with loop postexpectation $f$ and loop-entry state $\sigma$.
For `wp` and `ert`, the encoding has verification pre-expectation

$$
    \mathrm{vc}\llbracket C\rrbracket(f)(\sigma) =
    \begin{cases}
        \sup_{n\in\mathbb{N}} I_n(\sigma) & \text{if } I \text{ is inductive with respect to } f \text{ from } \sigma, \\
        0 & \text{otherwise.}
    \end{cases}
$$

For `wlp` and `uwlp`, the dual encoding gives $\inf_{n\in\mathbb{N}} I_n(\sigma)$ when $I$ is inductive and $\infty$ otherwise.

### Local Inductive Invariants {#local-invariants}

As in [Park induction](./induction#local-inductive-invariants), `havoc` retains facts about unmodified variables.
Write $\operatorname{Havoc}(\sigma,\mathit{vars})$ for the states that agree with $\sigma$ outside the variables modified by the loop.
With $I_{-1}$ equal to the terminator, local inductivity for a lower bound means

$$
    \forall \sigma'\in\operatorname{Havoc}(\sigma,\mathit{vars}).\quad
    \forall n\in\mathbb{N}.\quad
    I_n(\sigma')\leq \Phi_f(I_{n-1})(\sigma').
$$

For an upper bound the inequality is reversed.

<details>
<summary>Local Inductivity of the Countdown</summary>

Suppose `p == 0` at entry to the following loop in a `@wp proc` with `post 1`.

```heyvl
@omega_invariant(n, [p > 0 || x <= n])
while x > 0 {
    x = x - 1
}
```

Since the body leaves `p` unchanged, the family reduces to `[x <= n]` and proves termination.
Adding `p = p` to the body makes Caesar havoc `p` as well, and the check at $n=0$ fails for $p>0$ and $x>0$.

</details>

### Soundness of the Encoding

For a lower bound with $I_{-1}=0$, inductivity and monotonicity of $\Phi_f$ give

$$
    I_n \sqsubseteq \Phi_f^{\,n+1}(0) \sqsubseteq \operatorname{lfp}(\Phi_f)
$$

on the states in $\operatorname{Havoc}(\sigma,\mathit{vars})$.
Taking the supremum over $n$ gives the claimed lower bound at loop entry.
Dually, each unfolding from the top of the selected lattice bounds the greatest fixed point from above, so the infimum of the $I_n$ is an upper bound.
