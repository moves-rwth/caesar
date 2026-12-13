---
title: Soundness of Proof Rules
sidebar_position: 0
description: Approximations, sound verifications and refutations.
---

```mdx-code-block
import Citation from '@site/src/components/Citation';
import {references as sources} from '@site/src/data/references';

export const references = {
  kaminski: {
    ...sources.kaminski2019,
    href: "https://publications.rwth-aachen.de/record/755408/files/755408.pdf#page=91",
  },
  reward: sources.totalExpectedRewards2024,
  oopsla: {
    ...sources.heyvl2023,
    href: "/docs/publications#oopsla-23",
  },
};
import Mermaid from '@theme/Mermaid';
import Tabs from '@theme/Tabs';
import TabItem from '@theme/TabItem';
import Link from '@docusaurus/Link';
import { Fragment } from 'react';
import styles from './approximations.module.css';
import { QuickGuide } from '@site/src/components/ProofRuleQuickCard';
import { TokLFP, TokGFP, TokProc, TokCoproc, TokExact, TokOver, TokUnder, TokUnknown } from '@site/src/components/SemanticToken';
import { FIXED_POINTS, PROOF_RULES } from '@site/src/data/proofRules';

export function selectRuleCases(fixedPoint, approximation, refutation = false) {
  return Object.values(PROOF_RULES).flatMap(rule => rule.cases
    .filter(ruleCase => ruleCase.fixedPoint === fixedPoint
      && ruleCase.approximation === approximation
      && (!refutation || ruleCase.refutation))
    .map(ruleCase => ({ rule, calculi: ruleCase.calculi })));
}
```

# Soundness of Proof Rules

Using a proof rule to verify a HeyVL program can introduce approximations compared to the original program semantics.
These approximations influence guarantees Caesar gives during verification:

1. **Sound verification:** verification succeeds $\implies$ property holds for original program.
2. **Sound refutation:** verification fails $\implies$ property does not hold for original program (counterexample is valid).

Without sound verification, a property may not hold for the original program (_unsound verification_).
On the other hand, without sound refutations, a counter-example may be _spurious_ (not valid in the original program).
However, it still is a _counter-example to verification_, which can be used to e.g. improve loop invariants.

Most program verifiers aim for sound verifications, but Caesar also supports sound refutations.
This is useful when you want to show that a certain expectation is not a lower or upper bound.

This guide gives an overview of Caesar's proof rules and how they affect soundness of verifications and refutations.
Caesar gives diagnostics when a verification or refutation might be unsound because of an incompatible proof-rule/calculus setup.
For an overview of what Caesar does and does not check automatically, see [What Is Checked By Caesar](#what-is-checked).

## Quick Overview

To verify or refute a lower/upper bound (<TokProc />/<TokCoproc />), the proof rules must induce the right approximation (<TokOver />/<TokUnder />) between original semantics ($orig$) and verification condition semantics ($vc$).
See [Proof Rule Approximations](#proof-rule-approximations) for the conditions on individual rules.

{(() => {
  const cards = [
    { mode: 'Verification', kind: <TokProc />, boundHint: 'lower bounds', approx: 'Under' },
    { mode: 'Verification', kind: <TokCoproc />, boundHint: 'upper bounds', approx: 'Over' },
    { mode: 'Refutation', kind: <TokProc />, boundHint: 'lower bounds', approx: 'Over' },
    { mode: 'Refutation', kind: <TokCoproc />, boundHint: 'upper bounds', approx: 'Under' },
  ];

  return <QuickGuide cards={cards.map(card => ({
    ...card,
    rows: FIXED_POINTS.map(({ id, calculi }) => ({
      id,
      semantics: id === 'lfp' ? <TokLFP /> : <TokGFP />,
      calculi: calculi.map(label => ({ href: '#calculus-annotations', label })),
      rules: selectRuleCases(id, card.approx, card.mode === 'Refutation')
        .flatMap(({ rule, calculi: ruleCalculi }) => {
          const labels = rule.annotations.length ? rule.annotations : ['calls'];
          const qualifier = ruleCalculi.length < calculi.length ? ruleCalculi.join(', ') : undefined;
          return labels.map(label => ({ href: rule.href, label, qualifier }));
        }),
    })),
  }))} />;
})()}

<div className={styles.exampleBox}>
<div className={styles.exampleBoxTitle}>Example: Sound and Unsound Proofs and Refutations</div>

The following examples use the same geometric loop.
It continues with probability $1/2$ on each iteration, so the expected final value of `x` is `init_x + 1`.

<Tabs groupId="full-spectrum-outcomes">
  <TabItem value="sound-proof" label="Sound Proof">
<div className={styles.fullSpectrumCode}>

Caesar verifies that `init_x + 2` is an upper bound using the superinvariant `ite(cont, x + 1, x)`.

```heyvl {1-2}
@wp coproc sound_proof(init_x: UInt) -> (x: UInt)
    pre init_x + 2
    post x
{
    x = init_x
    var cont: Bool = true
    @invariant(ite(cont, x + 1, x))
    while cont {
        cont = flip(0.5)
        if cont { x = x + 1 } else {}
    }
}
```
</div>
  </TabItem>
  <TabItem value="sound-refutation" label="Sound Refutation">
<div className={styles.fullSpectrumCode}>

[Unrolling](./unrolling#bounded-model-checking) can refute the proposed upper bound `init_x` without an invariant.
At `init_x = 0`, the unrolling gives a lower bound of $1/4$ from executions that continue once and then exit.
This exceeds the proposed upper bound `init_x`, so Caesar reports a _counterexample to the property_.

```heyvl {1-2}
@wp coproc sound_refutation(init_x: UInt) -> (x: UInt)
    pre init_x
    post x
{
    x = init_x
    var cont: Bool = true
    @unroll(3)
    while cont {
        cont = flip(0.5)
        if cont { x = x + 1 } else {}
    }
}
```

<details>
<summary>Refuting a Lower Bound by Induction</summary>

For the same loop, we can also refute the claim that the expected final value of `x` is *at least* `init_x + 2`.
We use a `proc` to state this lower bound.
With `@wp`, [Park induction](./induction#using-induction) checks a superinvariant in both a `proc` and a `coproc`.

```heyvl {1-2,7}
@wp proc refute_by_induction(init_x: UInt) -> (x: UInt)
    pre init_x + 2
    post x
{
    x = init_x
    var cont: Bool = true
    @invariant(ite(cont, x + 1, x))
    while cont {
        cont = flip(0.5)
        if cont { x = x + 1 } else {}
    }
}
```

The superinvariant `ite(cont, x + 1, x)` gives the upper bound `init_x + 1` at loop entry.
This is strictly below the proposed lower bound `init_x + 2`, so Caesar reports a _counterexample to the property_.

</details>
</div>
  </TabItem>
  <TabItem value="unsound-proof" label="Unsound Proof">
<div className={styles.fullSpectrumCode}>

The proposed lower bound `init_x + 1` equals the upper bound from the superinvariant, so the verification condition holds.
Caesar reports _unsound verification_ because an upper bound alone cannot establish the proposed lower bound.

```heyvl {1-2}
@wp proc unsound_proof(init_x: UInt) -> (x: UInt)
    pre init_x + 1
    post x
{
    x = init_x
    var cont: Bool = true
    @invariant(ite(cont, x + 1, x))
    while cont {
        cont = flip(0.5)
        if cont { x = x + 1 } else {}
    }
}
```
</div>
  </TabItem>
  <TabItem value="unsound-refutation" label="Unsound Refutation">
<div className={styles.fullSpectrumCode}>

Caesar reports a _counterexample to verification_ because `1` fails the superinvariant check on exit states with `x > 1`.
The proposed upper bound `init_x + 1` holds for the original loop.

```heyvl {1-2,7}
@wp coproc unsound_refutation(init_x: UInt) -> (x: UInt)
    pre init_x + 1
    post x
{
    x = init_x
    var cont: Bool = true
    @invariant(1)
    while cont {
        cont = flip(0.5)
        if cont { x = x + 1 } else {}
    }
}
```
</div>
  </TabItem>
</Tabs>
</div>

## Original Program Semantics

The _original semantics_ ($orig$) is the semantics of the high-level program, which may feature constructs such as loops and recursion.
During verification, we want to obtain sound results with respect to the original semantics.
There are different ways to define the original semantics, but here we are mainly concerned with how they differ in their treatment of nonterminating loop and recursion runs.

### A Zoo of Original Semantics

We distinguish:

- **Least Fixed Point** (<TokLFP />) Semantics: while loops and recursive calls are interpreted via _least_ fixed points.
  - This is used in calculi such as $wp$ and $ert$.
  - In short: "nonterminating runs contribute post $0$ to the expected value".
- **Greatest Fixed Point** (<TokGFP />) Semantics: while loops and recursive calls are interpreted via _greatest_ fixed points.
  - This is used in the one-bounded $wlp$ and unbounded $uwlp$ calculi.
  - The top element is $1$ for $wlp$ and $\infty$ for $uwlp$.
  - For one-bounded $wlp$, nonterminating runs contribute $1$ to the expected value.

### Calculus Annotations {#calculus-annotations}

Caesar supports procedure annotations to make the intended calculus explicit:

- `@wp`: weakest pre-expectation calculus (least fixed points, nontermination contributes `0`).
- `@wlp`: one-bounded weakest liberal pre-expectation calculus (greatest fixed points over expectations in `[0, 1]`, with top `1`).
- `@uwlp`: unbounded weakest liberal pre-expectation calculus (greatest fixed points over `EUReal` expectations, with top `\infty`).
- `@ert`: expected runtime calculus (least fixed points).

These annotations let Caesar check additional soundness conditions for proof-rule usage.

:::note RECOMMENDED PAPERS
We recommend reading the following literature for formal accounts of the above semantics:

- <Citation {...references.kaminski} locator="Chapter 4" variant="full">Formal accounts of wp (least fixed-point) and wlp (greatest fixed-point) semantics.</Citation>

- <Citation {...references.reward} variant="full">A detailed account of least fixed-point semantics for total expected rewards.</Citation>
:::

### How Caesar Selects Original Semantics

A calculus annotation fixes the semantics of every loop in the procedure.
For a given calculus, the [proof rule](#proof-rule-approximations) determines how Caesar approximates the loop's preexpectation.
Switching between a <TokProc /> and a <TokCoproc /> changes the proposed bound from a lower bound to an upper bound or vice versa.
The approximation stays the same.

Without a calculus annotation, each loop rule infers its semantics from its arguments and the procedure kind.

- [Induction and k-induction](./induction#soundness) default to <TokGFP /> in a <TokProc /> and <TokLFP /> in a <TokCoproc />.
- [Loop unrolling](./unrolling#usage) and [ω-invariants](./omega-invariants#soundness) default to <TokLFP /> in a <TokProc /> and <TokGFP /> in a <TokCoproc /> unless an explicit terminator selects the semantics.

## Approximations, Proofs, and Refutations

Correct results &mdash; sound verification or sound refutation &mdash; depend on how we approximate the original semantics ($orig$) by the _verification condition semantics_ ($vc$).
The verification condition semantics is the semantics of the verification conditions that Caesar generates and reasons about.

:::note RECOMMENDED READING
 Our paper <Citation {...references.oopsla} /> explains the verification condition semantics in detail and covers several of the proof rules.
:::


<figure className={`${styles.figureCard} ${styles.decisionFigure}`}>
    <Mermaid value={`
%%{init: {
  'themeVariables': { 'edgeLabelBackground': '#ffffff' },
  'flowchart': { 'nodeSpacing': 22, 'rankSpacing': 20, 'padding': 6 }
}}%%
flowchart LR
    subgraph L[" "]
        direction TB
        LB["Lower Bound (proc)"]
        UB["Upper Bound (coproc)"]
    end

    subgraph R[" "]
        direction TB
        UNDER(["Under-approximation"])
        OVER(["Over-approximation"])
    end

    LB -->|Verification| UNDER
    LB -->|Refutation| OVER
    UB -->|Verification| OVER
    UB -->|Refutation| UNDER

    classDef bound fill:#edf2ff,stroke:#5b79b5,stroke-width:1px,color:#111;
    classDef approx fill:#eaf7ed,stroke:#5e946b,stroke-width:1px,color:#111;
    class LB,UB bound;
    class UNDER,OVER approx;

    style L fill:none,stroke:none;
    style R fill:none,stroke:none;

    linkStyle 0,2 stroke:#1f4b99,stroke-width:2.2px,color:#1f4b99,font-weight:bold,font-size:14px;
    linkStyle 1,3 stroke:#8a2b0f,stroke-width:2.2px,color:#8a2b0f,font-weight:bold,font-size:14px;
`} />
    <figcaption>Overview of which approximation is required to verify/refute lower/upper bounds.</figcaption>
</figure>

We distinguish between four kinds of approximations: <TokExact />, <TokOver />, <TokUnder />, or <TokUnknown />.
Correct results also depend on whether you reason about lower bounds (<TokProc />) or upper bounds (<TokCoproc />).
We explain the details in this section.

The figure gives a quick overview: for lower bounds (<TokProc />), _verification_ requires <TokUnder /> and _refutation_ requires <TokOver /> approximations; for upper bounds (<TokCoproc />), _verification_ requires <TokOver /> and _refutation_ requires <TokUnder /> approximations.
With <TokExact /> approximations, both verifications and refutations are sound; with <TokUnknown /> approximations, neither verifications nor refutations are sound.

<!-- Clear the floating figure above -->
<div style={{"clear": "both"}} />

### Kinds of Approximations

<figure className={`${styles.figureCard} ${styles.latticeFigure}`}>
    <Mermaid value={`
graph TD;
    Exact-->Over;
    Exact-->Under;
    Over-->Unknown;
    Under-->Unknown;
`} />
    <figcaption>Arrows indicate one approximation being stronger than the other.</figcaption>
</figure>

We distinguish four kinds of approximations between the original semantics ($orig$) and the verification condition semantics ($vc$). Let $S$ be a HeyVL statement and $X$ be a post-expectation.

- <TokExact />: No approximation is performed. <br></br> Formally: $orig[S](X) = vc[S](X)$ for all $X$.
- <TokUnder />: The pre-expectation is approximated from below. <br></br> Formally: $orig[S](X) \geq vc[S](X)$ for all $X$.
- <TokOver />: The pre-expectation is approximated from above. <br></br> Formally: $vc[S](X) \geq orig[S](X)$ for all $X$.
- <TokUnknown />: None of the above holds.

Approximations are compositional[^1].
For example, the sequential composition $S_1;~ S_2$ of two <TokExact /> statements $S_1, S_2$ is also <TokExact />.
Same for <TokOver /> and <TokUnder />.
Combining <TokExact /> with either <TokOver /> or <TokUnder /> yields the respective approximation.
However, combining <TokOver /> and <TokUnder /> statements results in an <TokUnknown /> approximation.

[^1]: Compositionality of approximations follows from the fact that the semantics of HeyVL's statements is monotonic with respect to the expectation ordering. The only exception are non-monotonic negation statements, which always yield an <TokUnknown /> approximation.

### Sound Verifications

When Caesar says that a (co)proc is verified, then a bound on verification condition semantics ($vc$) has been established.

In a <TokProc />, Caesar reasons about lower bounds $pre$ of the verification condition semantics ($vc$), i.e. $pre \leq vc[S](post)$.

- If $vc[S](post)$ is an <TokUnder /> approximation of the original semantics ($orig$), then we have sound verifications:

$$
\texttt{pre} \;\leq\; vc[S](post) \;\leq\; orig[S](post).
$$

Dually, in a <TokCoproc />, Caesar reasons about upper bounds $pre$ of the verification condition semantics ($vc$), i.e. $pre \geq vc[S](post)$.

- If $vc[S](post)$ is an <TokOver /> approximation of the original semantics ($orig$), then we have sound verifications:

$$
\texttt{pre} \;\geq\; vc[S](post) \;\geq\; orig[S](post).
$$

The results also apply for <TokExact /> approximations.

### Sound Refutations

When Caesar gives a counterexample for a (co)proc, then a bound on verification condition semantics ($vc$) has been refuted.

In a <TokProc />, a refutation means showing that $pre \nleq vc[S](post)$.

- If $vc[S](post)$ is an <TokOver /> approximation of the original semantics ($orig$), then we have sound refutations because $pre$ cannot be a lower bound of $orig[S](post)$:

$$
\texttt{pre} \;\nleq\; vc[S](post) \;\land\; vc[S](post) \;\geq\; orig[S](post) \;\Rightarrow\; \texttt{pre} \;\nleq\; orig[S](post).
$$

Dually, in a <TokCoproc />, a refutation means showing that $pre \ngeq vc[S](post)$.

- If $vc[S](post)$ is an <TokUnder /> approximation of the original semantics ($orig$), then we have sound refutations because $pre$ cannot be an upper bound of $orig[S](post)$:

$$
\texttt{pre} \;\ngeq\; vc[S](post) \;\land\; vc[S](post) \;\leq\; orig[S](post) \;\Rightarrow\; \texttt{pre} \;\ngeq\; orig[S](post).
$$

The results also apply for <TokExact /> approximations.

<details>
    <summary>Formal Proof: Sound Refutations in <TokProc />s</summary>

    Let a <TokProc /> not verify ($pre \nleq vc[S](post)$) and let $vc[S](post)$ be an <TokOver /> approximation ($vc[S](post) \geq orig[S](post)$).
    For the sake of a contradiction, assume $pre \leq orig[S](post)$.

    By transitivity with $orig[S](post) \leq vc[S](post)$, we get
    $pre \;\leq\; orig[S](post) \;\leq\; vc[S](post)$, hence $pre \leq vc[S](post)$, contradicting $pre \nleq vc[S](post)$.
    Therefore $pre \nleq orig[S](post)$.

</details>

## Proof Rule Approximations

The table gives the approximations for sound verification in the indicated procedure kind.
See the [Quick Overview](#quick-overview) for supported refutations.

<table>
  <thead>
    <tr>
      <th>Original Semantics</th>
      <th>Approximation</th>
      <th>Rules for Verification</th>
    </tr>
  </thead>
  <tbody>
    {FIXED_POINTS.flatMap(({ id, calculi }) => ['Over', 'Under'].map(approximation => (
      <tr key={`${id}:${approximation}`}>
        <td>{id === 'lfp' ? <TokLFP /> : <TokGFP />}</td>
        <td>
          {approximation === 'Over' ? <TokOver /> : <TokUnder />}
          {' in a '}
          {approximation === 'Over' ? <TokCoproc /> : <TokProc />}
        </td>
        <td>
          {selectRuleCases(id, approximation).map(({ rule, calculi: ruleCalculi }) => (
            <div key={rule.href}>
              <Link to={rule.href}>{rule.title}</Link>
              {rule.annotations.length > 0 && (
                <> ({rule.annotations.map((annotation, index) => (
                  <Fragment key={annotation}>{index > 0 && ', '}<code>{annotation}</code></Fragment>
                ))})</>
              )}
              {ruleCalculi.length < calculi.length && <> with <code>{ruleCalculi.join(', ')}</code></>}
            </div>
          ))}
        </td>
      </tr>
    )))}
  </tbody>
</table>

If the callee satisfies its specification, the [procedure call rule](../heyvl/procs#calling-procedures) gives a lower bound on its preexpectation for a <TokProc /> and an upper bound for a <TokCoproc />.
For recursive calls, the [calculus restrictions](#what-is-checked) also apply.

For loops, the loop-body approximation must be compatible with the chosen rule.
For example, for k-Induction under <TokLFP />, the loop body must be <TokOver /> so the whole loop is <TokOver />.
The [`@ast`](./ast#new-proof-rule), [`@ast_sublevel`](./ast-sublevel), [`@past`](./past#past-from-ranking-superinvariants), and [`@ost`](./ost) annotations require the loop body to be <TokExact />.

Caesar checks the side conditions of these rules in generated procedures.
For example, once the side conditions of `@ast` hold, its lower bound can prove a <TokProc /> specification or refute a <TokCoproc /> specification.
If any side condition remains unproved, Caesar cannot use the bound for either conclusion.
If the procedure's verification condition holds but a side condition remains unproved, Caesar reports `Verification incomplete` and lists the unproved side conditions.

For [unrolling](./unrolling#usage) and [ω-invariants](./omega-invariants#soundness), omit the terminator so the calculus selects the starting value.
For example, `@wp` starts at `0`, a lower bound on the loop's weakest preexpectation.
Starting at `1` instead would give `1` after every unfolding of `while true {}`, although its weakest preexpectation is `0`.
Caesar compares an explicit terminator with the default literal for the calculus.
If they differ, Caesar warns and still uses the approximation shown in the table.
You must justify that the terminator bounds the loop's preexpectation from below for `@wp` and `@ert` or from above for `@wlp` and `@uwlp`.

## What Is Checked By Caesar {#what-is-checked}

HeyVL is designed as an intermediate verification language and intentionally allows dangerous constructs.
See our OOPSLA '23 paper <Citation {...references.oopsla} /> for more background.

Caesar checks many proof-rule soundness conditions automatically, but not all modeling assumptions.

**Hard errors:**

- In calculus-annotated procedures, calling a procedure with a conflicting calculus annotation is rejected, including calls between `@wlp` and `@uwlp`.
- Potentially recursive calls are rejected where Park induction is not sound (`@wp proc`, `@wlp coproc`, `@uwlp coproc`, `@ert proc`).

**Diagnostics during verification:**

- Caesar tracks approximation information per procedure, errors when a proof result may be unsound, and marks counterexamples as potentially spurious when they may not be valid.

**Not checked:**

- Contradictions make verification trivially succeed — e.g., `assume ?(false)` in a `proc`; [contradictory axioms](../heyvl/domains#axioms-as-assumptions) are a common source.
- There is no enforcement that `@ert` procedures contain `tick` statements, nor that `@wp`/`@wlp`/`@uwlp` procedures do not.
