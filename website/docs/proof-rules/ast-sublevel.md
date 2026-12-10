---
description: Prove almost-sure termination using a supermartingale and a separate natural-number rank.
sidebar_position: 5.5
---

# Almost-Sure Termination via Sublevel Sets

```mdx-code-block
import Citation from '@site/src/components/Citation';
import ProofRuleGuarantee from '@site/src/components/ProofRuleGuarantee';
import ExampleSources from '@site/src/heyvl-examples/ExampleSources';
import planarSource from '@site/../tests/loop-rules/ast_sublevel/planar-walk.heyvl?raw';
import planarDownload from '@site/../tests/loop-rules/ast_sublevel/planar-walk.heyvl?download';
import walkSource from '@site/../tests/loop-rules/ast_sublevel/random-walk-square-rank.heyvl?raw';
import walkDownload from '@site/../tests/loop-rules/ast_sublevel/random-walk-square-rank.heyvl?download';
import {references} from '@site/src/data/references';
```

<ProofRuleGuarantee rule="astSublevel" />

The `@ast_sublevel` annotation proves almost-sure termination using a rank $U$ and a separate potential $V$ <Citation {...references.probabilisticTermination2025} locator="Rule 3.2" />.
On each *sublevel* $V\le r$, a bounded rank and a uniform positive chance of exiting or decreasing the rank ensure that the loop almost surely exits or leaves the sublevel.
Since $V$ does not increase in expectation, the probability of reaching $V>r$ tends to zero as $r$ grows.

<span id="verification-conditions" />

## Formal Theorem

For `while G { B }` on states $\Sigma$, choose

- an invariant $I \colon \Sigma \to \{\mathsf{false}, \mathsf{true}\}$,
- a potential $V \colon \Sigma \to \mathbb{R}_{\ge 0}$ and a rank $U \colon \Sigma \to \mathbb{N}$,
- bounds $p, M \colon \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$.

Assume the following five implications hold pointwise for every $r \ge 0$.

1. **Invariant.**

   $$
   I \land G \quad\Longrightarrow\quad \mathrm{wp}\llbracket B\rrbracket([I]) = 1.
   $$

2. **Potential.**

   $$
   I \land G \quad\Longrightarrow\quad \mathrm{awp}\llbracket B\rrbracket([G] \cdot V) \le V.
   $$

3. **Probability bound.**

   $$
   I \quad\Longrightarrow\quad 0 < p(r) \le 1.
   $$

4. **Rank bound.**

   $$
   I \land G \land V \le r \quad\Longrightarrow\quad U \le M(r).
   $$

5. **Progress.** Write $u$ for the rank at the start of the iteration.

   $$
   \begin{aligned}
   I \land G \land V \le r \land U = u \\
   {}\Longrightarrow\quad
   \mathrm{wp}\llbracket B\rrbracket\bigl([\neg G \lor U < u]\bigr) \ge p(r).
   \end{aligned}
   $$

Under these conditions the loop [terminates almost surely](#soundness) from every state satisfying $I$, under every scheduler.

## Usage

Place `@ast_sublevel(I, V, U, r, prob, bound)` immediately before the loop in an `@wp proc`.
Here the loop tracks the distance to the origin in the fair random walk of <Citation {...references.probabilisticTermination2025} locator="Example 3.5" />.

```mdx-code-block
<ExampleSources exampleId="symmetric-random-walk" sources={[{
  variantId: 'square-rank', code: walkSource, downloadUrl: walkDownload, highlight: '7-14',
}]} />
```

- **`I`** is a `Bool` expression giving the loop invariant.
- **`V`** is a `UReal` expression giving the potential.
- **`U`** is a `UInt` expression giving the rank.
- **`r`** is a variable name.
  The annotation binds it as a `UReal` in the last two arguments.
- **`prob`** is a `UReal` expression giving a positive lower bound on the probability of exit or rank decrease on `V <= r`.
- **`bound`** is a `UReal` expression giving an upper bound on the rank on `V <= r`.

In `prob` and `bound`, use only `r` and variables the loop leaves unchanged.

### Loop Body

The loop body may use assignments, initialized local variables, pure functions, sampling, conditionals, and demonic choice (`if \cap` or `havoc`, including over infinite domains).
The proof rule does not allow nested loops, procedure calls, proof commands or annotations, angelic or additive choice, rewards, or weights in the loop body.

## Examples

### Planar Random Walk

The planar walk chooses one of four neighboring points uniformly and stops at the origin <Citation {...references.probabilisticTermination2025} locator="Example 3.5" />.
The rank `abs_int(x) + abs_int(y)` is the distance to the origin in unit steps.
At least one move brings the walk closer, which gives the progress bound `0.25`.

```mdx-code-block
<ExampleSources exampleId="planar-random-walk" sources={[{
  variantId: 'ast-sublevel', code: planarSource, downloadUrl: planarDownload,
  start: '@wp\nproc planar_random_walk', highlight: '8-11',
}]} />
```

This certificate uses $V = \ln\bigl(64 \cdot (2 \cdot (x^2 + y^2) - 1)\bigr)$ away from the origin and $V = 0$ at the origin.
With the logarithm laws supplied in the file, Caesar checks that the four neighboring potentials average at most $V$ and that $V \le r$ implies $U \le \lceil e^r \rceil$.

## Soundness

For the loop $C$, almost-sure termination and preservation of $I$ give

$$
[I] \sqsubseteq \mathrm{wp}\llbracket C\rrbracket([I \land \neg G]).
$$

Fix a scheduler, an initial state $s$ satisfying $I$, and a threshold $r>V(s)$.
While the loop stays active on $V\le r$, the rank can decrease at most $\lfloor M(r)\rfloor$ times in succession.
Thus in every block of $N=\lfloor M(r)\rfloor+1$ iterations, the conditional probability of exiting or leaving the sublevel is at least $p(r)^N$.
The probability of staying active on the sublevel forever is therefore zero.

By the maximal inequality for nonnegative supermartingales, the probability of ever exceeding $r$ is at most $V(s)/r$.
This also bounds the probability of nontermination, and tends to zero as $r$ tends to infinity.

## Internal Details

### HeyVL Encoding

Caesar generates a procedure for each verification condition and replaces the loop with

```heyvl
assert ?(I)
havoc modified_vars
assume ?(I && !G)
```

Here `modified_vars` contains the variables modified by the loop that remain in scope after it.
Run `caesar verify --print-core-procs random-walk-square-rank.heyvl` to inspect the procedures generated for the [one-dimensional walk](#usage).

### Verification Pre-Expectation Semantics

Let $E(s)$ contain the states satisfying $I\land\neg G$ that agree with the entry state $s$ on all unmodified variables.
For a postexpectation $f$, the encoding gives

$$
    \mathrm{vc}\llbracket\text{summary}\rrbracket(f)(s) =
    \begin{cases}
        \inf_{t\in E(s)} f(t) & \text{if } I(s),\\
        0 & \text{otherwise.}
    \end{cases}
$$

Since the loop terminates in $E(s)$ almost surely whenever $I(s)$ holds, the infimum is a [lower bound](./approximations.md#kinds-of-approximations) on the expected value of $f$ under every scheduler.
