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

The `@ast_sublevel` annotation proves almost-sure termination of a loop even when the rank $U$ used to measure progress increases in expectation.
A separate potential $V$ must not increase in expectation, counting zero on exit.
The [`@ast` annotation](./ast.md#new-proof-rule) uses a single variant for both purposes.

An iteration makes progress if it exits the loop or decreases $U$.
On each *sublevel set* $V \leq r$, we need an upper bound on $U$ and a uniform positive lower bound on the probability of progress.
Both bounds may depend on $r$.

Caesar adapts the martingale rule from <Citation {...references.probabilisticTermination2025} locator="Rule 3.2" /> to whole loop iterations.

<span id="verification-conditions" />

## Formal Theorem

Let $C$ be a loop `while G { B }` with state space $\Sigma$.
Choose

- an invariant $I \colon \Sigma \to \{\mathsf{false}, \mathsf{true}\}$,
- a potential $V \colon \Sigma \to \mathbb{R}_{\ge 0}$,
- a rank $U \colon \Sigma \to \mathbb{N}$,
- bounds $p, M \colon \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ on the probability of progress and the rank, respectively.

Caesar checks the following five conditions for every state and every threshold $r \geq 0$.
For lower bounds, $\mathrm{wp}$ takes the infimum of expected values over all schedulers.
For upper bounds, $\mathrm{awp}$ takes the supremum.

1. **Invariant.** Whenever $I$ and $G$ hold, the body $B$ must terminate almost surely in a state satisfying $I$.

   $$
   I \land G \quad\Longrightarrow\quad \mathrm{wp}\llbracket B\rrbracket([I]) = 1.
   $$

2. **Potential.** The expected potential after one iteration must be at most its value before the iteration.
   An iteration that exits the loop contributes zero.

   $$
   I \land G \quad\Longrightarrow\quad \mathrm{awp}\llbracket B\rrbracket([G] \cdot V) \le V.
   $$

3. **Probability bound.** Whenever $I$ holds, $p(r)$ must be positive and at most one.

   $$
   I \quad\Longrightarrow\quad 0 < p(r) \le 1.
   $$

4. **Rank bound.** If an iteration starts with $V \leq r$, then $U$ must be at most $M(r)$.

   $$
   I \land G \land V \le r \quad\Longrightarrow\quad U \le M(r).
   $$

5. **Progress.** If an iteration starts with $V \leq r$ and $U=u$, the probability of exiting the loop or decreasing $U$ below $u$ must be at least $p(r)$.

   $$
   \begin{gathered}
   I \land G \land V \le r \land U = u \\
   \Longrightarrow\;
   \mathrm{wp}\llbracket B\rrbracket\bigl([\neg G \lor U < u]\bigr) \ge p(r).
   \end{gathered}
   $$

Under these conditions, $C$ [terminates almost surely](#soundness) and preserves $I$ whenever $I$ holds initially.

$$
    [I] \sqsubseteq \mathrm{wp}\llbracket C\rrbracket([I \land \neg G]).
$$

## Usage

In an `@wp proc`, place `@ast_sublevel(I, V, U, r, prob, bound)` immediately before the loop.
Here we prove that a fair random walk reaches zero almost surely from every starting point <Citation {...references.probabilisticTermination2025} locator="Example 3.5" />.

```mdx-code-block
<ExampleSources exampleId="symmetric-random-walk" sources={[{
  variantId: 'square-rank', code: walkSource, downloadUrl: walkDownload, highlight: '7-14',
}]} />
```

We use the distance $x$ as the potential and its square $x^2$ as the rank.
For $x>0$, one iteration gives

$$
    \mathrm{wp}\llbracket B\rrbracket(x)=x,
    \qquad
    \mathrm{wp}\llbracket B\rrbracket(x^2)=x^2+1.
$$

The rank increases in expectation but decreases with probability $p(r)=1/2$.
On the sublevel set $x \leq r$, we have $x^2 \leq r^2$, so we can take $M(r)=r^2$.

### Inputs

- **`I`** is a `Bool` expression giving the loop invariant.
- **`V`** is a `UReal` expression giving the potential.
- **`U`** is a `UInt` expression giving the rank.
- **`r`** is a variable name.
  The annotation binds it as a `UReal` in the last two arguments.
- **`prob`** is a `UReal` expression for the lower bound $p(r)$ on the probability of progress.
- **`bound`** is a `UReal` expression for the upper bound $M(r)$ on the rank.

In `prob` and `bound`, use only `r` and variables the loop does not modify.

### Loop Body

The loop body may use assignments, initialized local variables, pure functions, sampling, conditionals, and demonic choice (`if \cap` or `havoc`, including over infinite domains).
The proof rule does not allow nested loops, procedure calls, proof commands or annotations, angelic or additive choice, rewards, or weights in the loop body.

## Examples

### Planar Random Walk

The [planar walk](../getting-started/zoo/planar-random-walk.mdx) chooses one of four neighboring points uniformly and stops at the origin <Citation {...references.probabilisticTermination2025} locator="Example 3.5" />.
We prove that it reaches the origin almost surely.

```mdx-code-block
<ExampleSources exampleId="planar-random-walk" sources={[{
  variantId: 'ast-sublevel', code: planarSource, downloadUrl: planarDownload,
  start: '@wp\nproc planar_random_walk', highlight: '8-11',
}]} />
```

At least one move decreases the rank $U=|x|+|y|$, so $p(r)=1/4$ suffices.
The potential is $V=\ln(\mathtt{weight}(x,y))+\ln 7+2\cdot\ln 3$.
The invariant `log_arguments(x, y)` ensures that the weights at the current point and its four neighbors are positive.
Using the arithmetic axioms in the file, Caesar checks that the expected potential after one step is at most $V$, counting zero on exit, and that $V \leq r$ implies $U \leq \lceil e^r\rceil$.
The [walkthrough](../getting-started/zoo/planar-random-walk.mdx#a-logarithmic-potential) explains why these inequalities hold.

## Soundness

The `@ast_sublevel` annotation lets Caesar verify lower bounds in an `@wp proc`.
Let $C$ be the original loop and $S$ its [HeyVL encoding](#heyvl-encoding).
If the loop body has an [exact encoding](./approximations.md#proof-rule-approximations) and the [five conditions](#formal-theorem) hold, then for every postexpectation $f$,

$$
    \mathrm{vc}\llbracket S\rrbracket(f) \sqsubseteq \mathrm{wp}\llbracket C\rrbracket(f).
$$

This [under-approximation](./approximations.md#kinds-of-approximations) may admit exit states that the loop never reaches.
A counterexample to verification therefore need not refute the lower bound for the original loop.

<details>
<summary>Differences from the published rule</summary>

In <Citation {...references.probabilisticTermination2025} locator="Rule 3.2" />, the invariant, potential, and rank depend on the program location as well as the variable values.

- **Steps.** The paper requires the rank to decrease on every assignment and nondeterministic transition, and with uniformly positive probability at probabilistic locations within each sublevel set.
  Caesar checks progress over one execution of $B$.
- **Exit.** The paper assigns zero to $U$ and $V$ at termination and requires $V$ to be positive elsewhere.
  Caesar permits $V=0$ while the guard holds, counts exit as progress, and sets the potential to zero on exit.
- **Bounds.** The paper requires the bounds to exist on each sublevel set.
  Caesar checks the expressions supplied for $p(r)$ and $M(r)$.

The relative completeness result <Citation {...references.probabilisticTermination2025} locator="Lemma 3.4" /> assumes finitely branching control-flow graphs.
It does not cover `havoc` over infinite domains.

</details>

## Internal Details

### HeyVL Encoding

Caesar generates a procedure for each verification condition and replaces the loop with the following block $S$.

```heyvl
assert ?(I)
havoc modified_vars
assume ?(I && !G)
```

The assertion checks $I$ at loop entry.
Here `modified_vars` contains the variables modified by the loop that remain in scope after it.
After `havoc`, we can assume $I$ and the negation of the guard.

Run `caesar verify --print-core-procs random-walk-square-rank.heyvl` to inspect the procedures generated for the [one-dimensional walk](#usage).

### Verification Pre-Expectation Semantics

Let $E(\sigma)$ be the set of states satisfying $I\land\neg G$ that agree with the entry state $\sigma$ on all unmodified variables.
For a postexpectation $f$, the encoding gives

$$
    \mathrm{vc}\llbracket S\rrbracket(f)(\sigma) =
    \begin{cases}
        \inf_{\tau\in E(\sigma)} f(\tau) & I(\sigma),\\
        0 & \neg I(\sigma).
    \end{cases}
$$

Whenever $I(\sigma)$ holds, the loop terminates in $E(\sigma)$ almost surely.
The infimum therefore bounds $\mathrm{wp}\llbracket C\rrbracket(f)(\sigma)$ from below.
