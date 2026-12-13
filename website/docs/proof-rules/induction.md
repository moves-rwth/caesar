---
description: Induction and k-Induction are proof rules for while loops.
sidebar_position: 2
---

# Induction and k-Induction

```mdx-code-block
import Citation from '@site/src/components/Citation';
import ProofRuleGuarantee from '@site/src/components/ProofRuleGuarantee';
import {references as sources} from '@site/src/data/references';

export const references = {
  kinduction: sources.kInduction2021,
  oopsla: {
    ...sources.heyvl2023,
    href: "https://arxiv.org/abs/2309.07781",
  },
  kaminski: {
    ...sources.kaminski2019,
    href: "https://publications.rwth-aachen.de/record/755408/files/755408.pdf#page=121",
  },
};
```

<ProofRuleGuarantee rule="induction" />

_Induction_ and the more general _$k$-induction_ are built-in proof rules to reason about `while` loops.
The *non-probabilistic* intuition goes as follows: induction requires an _invariant_ that is maintained by each loop iteration.
The invariant must hold before the loop, and then we are guaranteed that the invariant holds after the loop.
The rule corresponds to the well-known [proof rule for loops from Hoare logic](https://en.wikipedia.org/wiki/Hoare_logic#While_rule).

Generalized to *probabilistic* greatest-fixed-point semantics, induction allows us to prove a lower bound on the `wlp` or `uwlp` semantics of a loop.
$I$ must be an expression whose expected value does not decrease with each loop iteration.
Formally:
$$
    I \sqsubseteq [G] \cdot \mathrm{wlp}\llbracket Body \rrbracket(I) + [\neg G] \cdot f \quad\text{implies}\quad I \sqsubseteq \mathrm{wlp}\llbracket \texttt{while G \{ Body \}} \rrbracket(f)
$$
A dual version exists for `wp` and `ert` semantics.
The same inequality holds with `uwlp` in place of `wlp`, using the full `EUReal` lattice instead of the one-bounded lattice.

*$k$-induction* is a strictly stronger version of induction.
Refer to the paper presenting latticed k-induction <Citation {...references.kinduction} /> for more details.
It allows us to reason about multiple loop iterations: the invariant is not required to be re-established after just one loop iteration, but may be re-established after $1$, $2$, ..., up to $k$ loop iterations.

## Usage

### Using Induction

To use _induction_, simply add an `@invariant(I)` annotation to your loop with a probabilistic invariant `I`.
In this case, it is `ite(cont, c + 1, c)`.
```heyvl
@wp coproc geo1_induction(init_c: UInt) -> (c: UInt)
    pre init_c + 1
    post c
{
    c = init_c
    var cont: Bool = true
    @invariant(ite(cont, c + 1, c))
    while cont {
        var prob_choice: Bool = flip(0.5)
        if prob_choice { cont = false } else { c = c + 1 }
    }
}
```

The `@wp` annotation selects a *superinvariant* check.
For a loop with guard $G$, body $B$, and postexpectation $f$, Park induction gives

$$
    I \sqsupseteq [G] \cdot \mathrm{wp}\llbracket B \rrbracket(I) + [\neg G] \cdot f
    \quad\implies\quad I \sqsupseteq \mathrm{wp}\llbracket \texttt{while G \{ B \}} \rrbracket(f).
$$

At loop entry, `cont` is true and `c == init_c`, so the superinvariant gives the upper bound `init_c + 1`.
This proves the upper bound in the `coproc`.
If we change the declaration to `@wp proc` and the preexpectation to `init_c + 2`, the same superinvariant [refutes the proposed lower bound](./approximations#quick-overview).

### Using k-Induction

In `@k_induction(k, I)`, the positive integer literal `k` bounds the number of iterations used to check the candidate invariant `I`.
For the same geometric loop, two iterations suffice to prove the upper bound with the simpler candidate `c + 1`.

```heyvl
@wp coproc geo1_2induction(init_c: UInt) -> (c: UInt)
    pre init_c + 1
    post c
{
    c = init_c
    var cont: Bool = true
    @k_induction(2, c + 1)
    while cont {
        var prob_choice: Bool = flip(0.5)
        if prob_choice { cont = false } else { c = c + 1 }
    }
}
```
This program will not verify if `k` is set to `1` because the invariant `c + 1` is not 1-inductive.

`@k_induction(1, I)` is equivalent to `@invariant(I)`.
For larger $k$, Caesar uses the same bound direction and checks [inductivity over up to $k$ iterations](#k-induction-encoding-and-interpretation).

## Soundness

The [calculus annotation](./approximations#calculus-annotations) determines which bound induction supplies in both `proc`s and `coproc`s.
The procedure kind determines whether that bound can prove or refute the specification.

- **Least fixed points** (`@wp`, `@ert`).
  Caesar checks a superinvariant and computes an upper bound on the loop's preexpectation.
  This can prove an upper bound in a `coproc` or refute a lower bound in a `proc`.
- **Greatest fixed points** (`@wlp`, `@uwlp`).
  Caesar checks a subinvariant and computes a lower bound on the loop's preexpectation.
  This can prove a lower bound in a `proc` or refute an upper bound in a `coproc`.

Both rules require a candidate in the domain of the chosen calculus and a [compatible loop-body approximation](./approximations#proof-rule-approximations).
For least fixed points, the body must be exact or over-approximated.
For greatest fixed points, it must be exact or under-approximated.

Without a calculus annotation, induction defaults to least fixed points in a `coproc` and unbounded greatest fixed points in a `proc`.

## Internal Details

We give the encoding for greatest fixed points, where induction supplies a lower bound.
The same encoding applies to `@wlp` and `@uwlp` in their respective domains.
For least fixed points, the dual encoding supplies an upper bound.
See also the extended version of our OOPSLA '23 paper <Citation {...references.oopsla} locator="Appendix C" />.

### HeyVL Encoding

Internally, the loop with the `@invariant` annotation will be replaced in the following HeyVL encoding:
```heyvl
assert I            // I must hold before the loop
havoc modified_vars // forget values of all variables modified by the loop
validate
assume I            // assume I holds before each iteration
if G {
    Body
    assert I        // I must hold after the loop body
    assume ?(false) // nothing else to establish but I
} else {}
```

The comments indicate a classical (Boolean) interpretation of the encoding:
 1. The `assert I` statement checks that the invariant holds before the loop.
 2. The `havoc modified_vars` statement forgets the values of all variables that are modified by the loop body.
 3. The `validate` statement ensures that the following inductivity check is "classically" valid.
 4. The `assume I` statement checks that the invariant holds before each loop iteration.
 5. The `if G { Body ... } else {}` statement executes the loop body if the guard `G` holds.
 6. The `assert I` statement checks that the invariant holds after the loop body.
 7. The `assume ?(false)` statement says that there is nothing else to establish after the loop body, i.e., the invariant is the only thing we care about.

In the following, we dive into the formal details of the quantitative semantics and soundness of this encoding.

### Verification Pre-Expectation Semantics

For greatest fixed points, the encoding has the following verification preexpectation in state $\sigma$ for postexpectation $f$.
$$
    \mathrm{vc}\llbracket \texttt{@invariant(I) while G \{ B \}} \rrbracket(f)(\sigma) =
        \begin{cases}
            I(\sigma) & \text{if } I \text{ is an inductive invariant w.r.t. } f \text{ from } \sigma, \\
            0 & \text{otherwise~.}
        \end{cases}
$$
The two cases:
 1. If the invariant $I$ is *inductive* in the initial state $\sigma$, then the encoding evaluates to $I(\sigma)$ (the value of the invariant in that state).
 2. If the invariant is *not* inductive, then the encoding evaluates to $0$.

The check for whether $I$ is *inductive* corresponds to the part of the encoding above starting with the `assume I` statement.
In terms of `wlp` semantics, the common[^common-park-induction] definition of inductivity can be expressed as
$$
    \forall \sigma \in \mathsf{States}.\quad I(\sigma) \leq ([G] \cdot \mathrm{wlp}\llbracket B \rrbracket(I) + [\neg G] \cdot f)(\sigma)~.
$$

[^common-park-induction]: A thorough exposition on the usual definition of *inductive invariants* for probabilistic programming is found in <Citation {...references.kaminski} locator="Definition 5.1" />.

### Local Inductive Invariants

Caesar's encoding provides a more refined version of the inductivity check.
Intuitively, an invariant is _locally inductive_ if it is inductive in the initial state $\sigma$ and also in all states reachable from $\sigma$.

Reachability is over-approximated in this encoding by the set of states $\text{Havoc}(I, vars)$ that can be reached from $\sigma$ by modifying the variables $vars$ to arbitrary values.
Formally, we consider the set of states $\sigma'$ that agree with $\sigma$ on all variables except those in $vars$:
$$
    \text{Havoc}(\sigma, vars) = \{ \sigma' \in \mathsf{States} \mid \forall v \in \mathsf{Vars} \setminus vars.~ \sigma(v) = \sigma'(v) \}~.
$$
For greatest fixed points, $I$ is locally inductive with respect to $f$ from $\sigma$ if
$$
    \forall \sigma' \in \text{Havoc}(\sigma, vars).\qquad I(\sigma') \leq ([G] \cdot \mathrm{wlp}\llbracket B \rrbracket(I) + [\neg G] \cdot f)(\sigma').
$$

If the above condition holds, we can apply the theorem of *Park induction* on the sub-lattice of expectations defined on only the states $\text{Havoc}(\sigma, vars)$ to obtain for state $\sigma$:[^local-park-induction]
$$
    I(\sigma) \leq (\mathrm{gfp}\,X.~\Phi_f(X))(\sigma)~,
$$
where $\Phi_f(X)$ is defined as $[G] \cdot \mathrm{wlp}\llbracket B \rrbracket(X) + [\neg G] \cdot f$.
We call this technique _local Park induction_.

[^local-park-induction]: Formally, one maps every expectation $f \in \mathbb{E}$ to an expectation in the sub-lattice $\mathbb{E}_{\sigma,vars}$ local to $\sigma$ with modified variables $vars$: $\hat{f}(\hat{\sigma}) = f(\sigma)$ where $\hat{\sigma}$ is given by $\hat{\sigma}(v) = \sigma(v)$ if $v \in vars$ and $\hat{\sigma}(v) = \sigma'(v)$ otherwise. In addition, one needs to adjust the definition of $\Phi_f$ to be defined on $\mathbb{E}_{\sigma,vars}$ instead of $\mathbb{E}$.

<details>
<summary>Example: The Advantage of *Local Invariants*</summary>

Consider the following example, where an upper bound is verified on the expected runtime of a geometric loop.
```heyvl
@ert coproc geo_past(p: UReal) -> (c: UInt)
    pre ite(p < 1, 1/(1-p), \infty)
    post 0
{
    c = 0
    var cont: Bool = true
    @invariant(ite(cont, 1/(1-p), 0))
    while cont {
        reward 1
        cont = flip(p)
        if cont { c = c + 1 } else {}
    }
}
```

The above example works *only* because we check for _local inductivity_ of the invariant `ite(cont, 1/(1-p), 0)`.
Here, local inductivity allows Caesar to use the fact that $p < 1$ holds during the loop.

For a counter-example to verification, consider the modified program below which modifies the variable `p` inside the loop.
It is modified by a trivial assignment `p = p`, so it does not change the loop's actual semantics.
However, Caesar will now `havoc` the variable `p` as well, which means that the invariant `ite(cont, 1/(1-p), 0)` is no longer inductive.

```heyvl
@ert coproc geo_past(init_p: UReal) -> (c: UInt)
    pre ite(init_p < 1, 1/(1-init_p), \infty)
    post 0
{
    var p: UReal = init_p
    c = 0
    var cont: Bool = true
    @invariant(ite(cont, 1/(1-p), 0))
    while cont {
        p = p // trivial assignment, but modifies `p`
        reward 1
        cont = flip(p)
        if cont { c = c + 1 } else {}
    }
}
```

The counter-example from Caesar shows that the variable `p` in the loop was assigned the value `2`, clearly indicating the global knowledge $p < 1$ has been lost.

Using the invariant annotation `@invariant(ite(p < 1, ite(cont, 1/(1-p), 0), \infty))` re-adds the lost information and makes the above program verify again.

</details>


### Soundness of the Encoding

For greatest fixed points, the encoding gives a lower bound for every postexpectation $f$ in the chosen domain and initial state $\sigma$.
$$
    \mathrm{vc}\llbracket \texttt{@invariant(I) while G \{ B \}} \rrbracket(f)(\sigma) \quad\leq\quad \mathrm{wlp}\llbracket \texttt{while G \{ B \}} \rrbracket(f)(\sigma)
$$

In case 1 of [the semantics of the above encoding](#verification-pre-expectation-semantics), the invariant $I$ is inductive w.r.t. $f$ from $\sigma$.
The encoding evaluates to $I(\sigma)$.
By [local Park induction](#local-inductive-invariants), this is a lower bound on the `wlp`-semantics of the loop, thus soundness holds.

In case 2, $I$ is not inductive.
However, $0$ is the trivial lower bound on the `wlp`-semantics of a loop, thus soundness holds trivially.

For least fixed points, Caesar uses `coassert`, `cohavoc`, `covalidate`, and `coassume` and reverses the inductivity inequality.
A superinvariant gives the upper bound $I(\sigma)$.
If the check fails, the encoding returns $\infty$, so a failed inductivity check alone can never refute a lower bound.

Case 2 is the one which would change when the `validate` statement was removed from the encoding.
For the very similar encoding of procedure calls, we give [an example where removing the `validate` statement leads to unsoundness](../heyvl/procs.md#procs-without-body), showing that the `validate` statement is crucial for soundness.

### k-Induction Encoding and Interpretation

The encoding is similar for k-induction (`@k_induction`).
It evaluates to $I(\sigma)$ if the candidate is $k$-inductive.
Otherwise it returns $0$ for greatest fixed points and $\infty$ for least fixed points.

Refer to the k-induction paper <Citation {...references.kinduction} /> for the precise definition and properties of k-inductive invariants.

For *2-induction* for lower bounds, one obtains an encoding of the following form:
```heyvl
assert I            // I must hold before the loop
havoc modified_vars // forget values of all variables modified by the loop
validate
assume I            // assume I holds before each iteration
if G {
    Body
    if ⊔ {              // angelic choice
        assert I        // I must hold after the loop body
        assume ?(false) // nothing else to establish but I
    } else {
        if G {
            Body
            assert I        // I must hold after the loop body
            assume ?(false) // nothing else to establish but I
        } else {}
    }
} else {}
```

One can go for an intuitive Boolean interpretation of this encoding of 2-induction.
It is similar to the [interpretation for (1-)induction](#heyvl-encoding), with the relevant difference in step 6 (marked in bold):
 1. The `assert I` statement checks that the invariant holds before the loop.
 2. The `havoc modified_vars` statement forgets the values of all variables that are modified by the loop body.
 3. The `validate` statement ensures that the following inductivity check is "classically" valid.
 4. The `assume I` statement checks that the invariant holds before each loop iteration.
 5. The `if G { Body ... } else {}` statement executes the loop body if the guard `G` holds.
 6. **The `if ⊔ { ... } else { ... }` allows choosing *angelically* whether to run the loop functional once or twice.**
 7. The `assert I` statements check that the invariant holds after each branch of the loop body.
 8. The `assume ?(false)` statements say that there is nothing else to establish after the loop body, i.e., the invariant is the only thing we care about.

Choosing higher values of `k` in the `@k_induction(k, I)` annotation will result in a similar encoding with nested angelic choices, *allowing to run the loop body up to $k$ times* to establish the invariant again.

Note that the angelic choices `if ⊔ { ... } else { ... }` can also be rewritten via `coassert` statements.
For the encoding of the loop iteration:
```heyvl
... // omitted
if G {
    Body
    coassert I // may stop here and establish I
    if G {
        Body
        assert I        // I must hold after the loop body
        assume ?(false) // nothing else to establish but I
    } else {}
}
```

The above explanation follows the version of $k$-induction for lower bounds on greatest fixed-point semantics.
However, in the literature, $k$-induction is often defined for upper bounds on least fixed-point semantics.[^literature-kind-upper-bounds]
Then, the explanation is dual, and the encoding is similar, but essentially just with the angelic choices `if ⊔ { ... } else { ... }` replaced by demonic choices `if ⊓ { ... } else { ... }`.

[^literature-kind-upper-bounds]: For example, the latticed k-induction paper <Citation {...references.kinduction} /> defines and interprets latticed $k$-induction only for upper bounds on least fixed-point semantics.
