---
description: A detailed introduction to quantitative specifications, proof annotations, and verification statements in HeyVL.
sidebar_position: 2
---

# Guide to HeyVL

```mdx-code-block
import Citation from '@site/src/components/Citation';
import {references as sources} from '@site/src/data/references';

export const references = {
  oopsla: {
    ...sources.heyvl2023,
    href: "https://arxiv.org/pdf/2309.07781.pdf",
  },
  cav: {
    ...sources.caesar2026,
    href: "https://link.springer.com/content/pdf/10.1007/978-3-032-32537-2_27.pdf?pdf=inline%20link",
    venue: "CAV",
  },
};
import ExampleSources from '@site/src/heyvl-examples/ExampleSources';
import WithPlayground from '@site/src/components/WithPlayground';
import upperSource from '@site/../tests/loop-rules/induction/chain/lossy_list_up.heyvl?raw';
import upperDownload from '@site/../tests/loop-rules/induction/chain/lossy_list_up.heyvl?download';
import lossySource from '@site/../tests/loop-rules/induction/chain/lossy_list.heyvl?raw';
import lossyDownload from '@site/../tests/loop-rules/induction/chain/lossy_list.heyvl?download';
```

The [first example](./first-example.mdx) shows how Caesar bounds the expected number of coin flips until the first heads.
This guide explains HeyVL in more detail, using a *lossy list traversal* to introduce user-defined types and functions, quantitative specifications, and loop invariants.
It then explains the verification statements used to encode proofs in HeyVL.

**Contents of This Guide**

```mdx-code-block
import TOCInline from '@theme/TOCInline';

<TOCInline toc={toc} />
```

## What Are HeyVL and Caesar?

### Architecture

<figure style={{"maxWidth": "400px", "float": "right", "width": "100%", "margin": "1em 0 1em 1.5em", "border": "1px solid gray", "padding": "1em", "borderRadius": "5px"}}>
    <figcaption style={{"textAlign": "center"}}>Architecture of Caesar</figcaption>
    <img src="/img/architecture-oopsla23.svg" />
</figure>

On the right, you can see the architecture of Caesar.
Caesar is designed as a _deductive verification infrastructure_ for probabilistic programs.

At the core is _HeyVL_, our _intermediate verification language_ (IVL).
An IVL is used to encode a wide range of verification problems and verification techniques into a common language.
In contrast to normal programming languages, IVLs can feature statements such as `assert` and `assume`.
Intuitively, `assert` checks a condition and fails if it's not true.
`assume` lets us make a logical assumption at arbitrary points in the program.
These can be used to encode proofs and proof rules into the IVL.
HeyVL is a _quantitative_ IVL, meaning that its verification statements (`assert`, `assume`, `havoc`...) do not only reason about Boolean statements (`x = 3`), but rather about quantities such as expected values (`[x = 3] * 0.5`).

The _verification condition generator_ (VC generator) converts a HeyVL program to a formula in our quantitative logic *HeyLo*.
This formula expresses the proof obligations of the HeyVL program.
For example, `assume [x = 3]; assert 0.5` is converted to the HeyLo formula `[x = 3] → 0.5`.
We will explain what this means later in this guide (see the section on [verification statements](#verification-statements)).
At the end, Caesar converts the HeyLo formula into a problem for an *SMT solver*; currently we use [Z3](https://github.com/Z3Prover/z3).
This allows us to check whether a program verifies *for all possible inputs*.
If verification fails, then the SMT solver can often return a counter-example, i.e. an input to the program so that the program does not verify.

Caesar supports a number of proof rules out of the box (see [proof rules documentation](../proof-rules/)).
For example, reasoning about *while loops* or recursion is done through proof rules.
By adding an annotation such as [`@invariant`](../proof-rules/induction.md) to a while loop, you instruct Caesar to use the *Park induction* proof rule.
However, this will internally desugar into normal HeyVL code which means these proof rules are *not* magic built-ins, but just a convenience in Caesar.
Thus, you can add your own proof rules with Caesar by encoding them in HeyVL.
That is the advantage of using an intermediate verification language such as HeyVL.

<!-- Clear the float of the figure above -->
<div style={{"clear": "both"}} />

:::info

Our OOPSLA '23 paper <Citation {...references.oopsla} /> gives the formal foundations of HeyVL and explains how to prove that its encodings represent the intended verification problems.
The CAV 2026 tool paper <Citation {...references.cav} /> describes Caesar's architecture and current capabilities.

:::

### Features

So, what can we do with HeyVL and Caesar right now?
Here's an incomplete list of features:

* Prove correctness and find bugs in probabilistic programs.
    * We have verified properties like lower and upper bounds on expected values, such as expected values on termination, expected runtimes, expected resource consumption, termination probabilities, and more.
    * Using proof rules like Park induction, k-induction, rules for positive almost-sure and almost-sure termination, or the optional stopping theorem.
* Use *HeyVL*, a *quantitative* intermediate verification language that
    * has generalized quantitative verification statements `assume`, `assert`, `havoc`, and nondeterministic choice,
    * features dual *co*-versions of verification statements to reason about *upper bounds* of expected values (the non-`co` statements are used to reason about *lower bounds*),
    * and through these allows you to encode new proof rules and use Caesar as a verifier for them.
* Use SMT solvers to reason symbolically about infinite-state probabilistic systems, unbounded loops, and recursion.
* Compositionally reason about programs, building bigger verified programs out of smaller verified parts using procedures.
* Define your own data types and define new functions in HeyVL, with support for *uninterpreted* definitions, i.e. those defined by logical *axioms* and thus may not even have an executable definition.
* Formally correct reasoning with theoretical guarantees. We do not use sampling algorithms such as [MCMC](https://en.wikipedia.org/wiki/Markov_chain_Monte_Carlo), but instead use logical reasoning about programs.


## Example: Lossy List Traversal {#verifying-our-first-program-lossy-list-traversal}

Each time we read a node, the read fails with probability $1/2$.
How does the probability of reading the entire list depend on its length?
You can [verify the complete example](#full-example) or follow the construction of the program and its proof below.

### The Probabilistic Program Itself

Let us start with the probabilistic program itself, without any HeyVL annotations.
`lossy_list` is a procedure that takes an input `init_l` of type `List` and returns an output list `l`.
`List` is a user-defined type [which we define below](#the-list-type).

```heyvl title="Unannotated HeyVL program"
proc lossy_list(init_l: List) -> (l: List)
{
    l = init_l
    while len(l) > 0 {
        var read_succeeds: Bool = flip(0.5)
        if read_succeeds {
            l = pop(l)
        } else {
            assert 0
        }
    }
}
```

#### What Does the Program Do?

1. We initialize the output `l` to the input `init_l`.
   In HeyVL, we cannot modify input variables, so we use `l` to keep track of the part of the list we still have to read.
2. The main part of the code is the `while` loop.
   It runs as long as the length of `l` is nonzero.

   In the loop body, `flip(0.5)` flips a fair coin.
   We save the result in a newly declared variable `read_succeeds` of type `Bool`.

   - If the result is `true`, we remove the first node of the list using `pop`.
   - If the result is `false`, we model a memory fault using [`assert 0`](#assumptions-and-assertions).
     This makes the contribution of the execution zero, regardless of what follows.

3. HeyVL does not have `return` statements.
   When the loop exits, the procedure returns the value of the output variable `l` declared after `->`.

There is more detailed documentation on HeyVL's [procedures](../heyvl/procs.md) and [statements](../heyvl/statements.md).

#### What Do We Want to Verify?

For a list of length one, we only need the first coin flip to come up `true`.
For a list of length two, both reads must succeed, giving probability $\tfrac12\cdot\tfrac12=\tfrac14$.
An empty list requires no reads and succeeds with probability one.

In this guide, we'll first verify that the probability of a successful traversal is at least $1/2$ for lists of length one.
We'll then see that the very same loop invariant lets us prove a lower bound of $2^{-n}$ for *every* list length $n$.

### User-Defined Datatypes and Functions

Our probabilistic program above is still missing a [specification](#specifications) and a [loop invariant](#invariants).
Before we can write either of them, we need to tell Caesar what `List`, `len` and `pop` mean.
We'll use a [domain](../heyvl/domains.md) for this.
A domain introduces a new type and can contain functions and axioms.

#### The List Type

Let's declare our list type, using the [built-in `UInt` type](../stdlib/numbers.md#uint) for nonnegative integers.

```mdx-code-block
<ExampleSources exampleId="lossy-list" sources={[{
  variantId: 'main', code: lossySource, downloadUrl: lossyDownload,
  title: 'The list operations and their axiom',
  start: 'domain List', end: '\n\n// Every successful read', highlight: '5-6',
}]} />
```

You will notice that we haven't said what the elements of a list are or how we store them.
We simply declare a domain `List` and two *uninterpreted* functions `len` and `pop` operating on this type.
For the purpose of verification, Caesar considers all interpretations of these functions that satisfy the axiom `list_pop`.

Why is this one axiom enough?
All we need to know about `pop` for our proof is that removing the first node of a nonempty list decreases its length by one.
The axiom also tells us that `len(pop(l))` is zero when `l` is empty, since `UInt` subtraction stops at zero.
The loop guard ensures that we never need this case.

The [trigger](../heyvl/expressions.md#triggers) gives the SMT solver a hint about when to use the axiom.
Here the expression `len(pop(l))` occurs when Caesar reasons backwards through `l = pop(l)`.

:::caution

Caesar assumes the [axioms it uses](../heyvl/domains.md).
If these axioms contradict each other, no interpretation satisfies them and verification can succeed for any specification!

:::

#### The Exponential Function

Remember that we want to prove a lower bound of $2^{-n}$ for a list of length $n$.
To write this bound as `exp(0.5, n)` in HeyVL, let's define the function `exp`.

```mdx-code-block
<ExampleSources exampleId="lossy-list" sources={[{
  variantId: 'main', code: lossySource, downloadUrl: lossyDownload,
  title: 'Powers with a nonnegative integer exponent',
  start: 'domain Exponentials', end: '\n\ndomain List', highlight: '2-3',
}]} />
```

The function `exp` takes a base and an exponent of type `UReal` and `UInt`, respectively.
We don't use the new type `Exponentials` itself, but all function definitions and axioms need a surrounding `domain`.

You might wonder why we chose this particular recursive definition.
The two cases of `ite` correspond precisely to the two cases we'll encounter in our proof.
For an empty list, `exp(0.5, 0)` gives us one.
For a nonempty list, unfolding the definition once gives us $1/2$ times the bound for a list with one fewer node.

Refer to the [documentation on domains and functions](../heyvl/domains.md) for more information.

### Specifications and Invariants

Now that we have provided all necessary definitions for the program, let us write the specification.
How do we tell Caesar that we want to prove a lower bound on a probability?

HeyVL uses *expectation-based reasoning*, a form of deductive reasoning about expected values of random variables.
Our OOPSLA '23 paper <Citation {...references.oopsla} /> gives the theoretical details.
For now, we'll provide some intuition.

#### Specifications

Let's start with lists of length one.
We extend our `lossy_list` declaration with a `pre` and a `post` clause.

```heyvl
@wlp
proc lossy_list(init_l: List) -> (l: List)
    pre [len(init_l) == 1] * 0.5
    post 1
{ ... }
```

What does this mean?
Caesar reasons backwards through the program, so let's start with `post`.
The postexpectation `1` assigns one to a completed traversal.
If a read fails, `assert 0` makes the contribution of that execution zero.
The expected value of this zero-or-one quantity is the probability of a successful traversal.

:::note[Nontermination]

The [`@wlp` calculus](../proof-rules/approximations.md#calculus-annotations) also counts nontermination as one.
Here every successful read removes one node, so after at most $n$ reads we have either reached the end or encountered a fault.
If the loop could run forever without encountering a fault, we would also have to account for the probability of nontermination.

:::

The preexpectation `[len(init_l) == 1] * 0.5` is a bit more interesting.
In a `proc`, Caesar has to show that `pre` is a *lower bound* on the value we obtain by reasoning backwards from `post`.
The Iverson bracket `[b]` evaluates to `1` if `b` is true and to `0` otherwise.
Thus, for a list of length one, we ask Caesar to prove a lower bound of $1/2$.
For all other lengths we only ask for a lower bound of zero, which holds for any probability.

#### Invariants and Other Proof Rules {#invariants}

In deductive verification, we use *proof rules* to reduce reasoning about programs with loops to reasoning about loop-free programs.
You may already know the [while rule from Hoare logic](https://en.wikipedia.org/wiki/Hoare_logic#While_rule).
There, a loop invariant is a predicate that holds before the loop and is preserved by each iteration.

The corresponding rule for our probabilistic loop is [Park induction](../proof-rules/induction.md).
Our invariant $I$ now assigns a number between zero and one to each possible length of the *remaining* list.
To prove that $I$ is a lower bound on the probability of successfully traversing that list, we have to show two things.

1. If the loop guard is true, $I$ must be a lower bound on the expected value of $I$ after one iteration.
2. If the loop guard is false, $I$ must be a lower bound on the postexpectation, in our case `1`.

So what is a valid invariant for our program?
Since we initialize `l` to `init_l`, why don't we just replace `init_l` by `l` in our preexpectation?

```heyvl title="First attempt at a loop invariant"
@invariant([len(l) == 1] * 0.5)
```

Consider a list of length one.
Our candidate invariant gives us $I(1)=1/2$.
If the read succeeds, we are left with an empty list, for which the candidate gives us $I(0)=0$.
A failed read contributes zero as well.
So the first condition fails!

$$
I(1)=\tfrac12 \;\not\leq\; \tfrac12\cdot I(0)+\tfrac12\cdot 0=0.
$$

The problem is that we still have to re-establish the invariant after the last successful read.
To get a lower bound of $1/2$ for a list of length one, we need a lower bound of *one* for the empty list.
Our specification never asked for this.

What about a list of length two?
With probability $1/2$ the first read succeeds, leaving us with the bound $I(1)=1/2$.
This gives us $I(2)=1/4$.
Continuing in this way, we arrive at $I(m)=2^{-m}$ for a remaining list of length $m$.
We give Caesar this invariant using the [`@invariant` annotation](../proof-rules/induction.md).

```mdx-code-block
<ExampleSources exampleId="lossy-list" sources={[{
  variantId: 'main', code: lossySource, downloadUrl: lossyDownload,
  title: 'The probability bound for the remaining list',
  start: '    l = init_l', end: '\n}', highlight: '2,6,8',
}]} />
```

Let's check the two conditions again.

1. For $m>0$, the axiom `list_pop` tells us that a successful read leaves $m-1$ nodes.
   A failed read contributes zero, so

   $$
   \tfrac12\cdot I(m-1)+\tfrac12\cdot0
   =\tfrac12\cdot2^{-(m-1)}
   =I(m).
   $$

2. At loop exit, $m=0$ and $I(0)=1$ matches the postexpectation.

With `@wlp`, Park induction gives us a lower bound on the greatest fixed point of the loop.
It remains to check that the bound we asked for in `pre` is at most the value of the invariant when we enter the loop.
For lists of length one we have $I(1)=1/2$, and for all other lists $I(m)\geq 0$ suffices.

But we have proved quite a bit more than we asked for!
Since `l = init_l` just before the loop, we can strengthen the specification to cover lists of *every* length without changing the invariant.

```mdx-code-block
<ExampleSources exampleId="lossy-list" sources={[{
  variantId: 'main', code: lossySource, downloadUrl: lossyDownload,
  title: 'Lower bound for every input list',
  start: '@wlp\nproc lossy_list', end: '\n{', highlight: '3',
}]} />
```

### Verifying the Complete Example {#full-example}

The complete example asks Caesar to verify the lower bound $2^{-n}$ for every input list of length $n$.

```mdx-code-block
<WithPlayground fallback={<p>Download the file and select <strong>Show run command</strong> for the verification command.</p>}>
  <p>Select <strong>Edit &amp; Verify</strong> to check the complete program in your browser.</p>
</WithPlayground>

<ExampleSources exampleId="lossy-list" sources={[{
  variantId: 'main', code: lossySource, downloadUrl: lossyDownload,
  title: 'Complete lossy list traversal',
}]} />
```

The same invariant also proves the earlier specification `pre [len(init_l) == 1] * 0.5`.
For lists of length one, both ask for a lower bound of $1/2$.
For every other length, the earlier specification asks only for a lower bound of zero.

### Reasoning About Upper Bounds (Coprocedures) {#upper-bounds}

So far, we have been reasoning about *lower bounds* on expected values.
What if we want to prove an *upper bound* instead?

A `coproc` is just like a `proc`, but the `pre` clause now gives an upper bound on the verification condition obtained from `post`.
HeyVL also has dual `co`-versions of its [verification statements](#verification-statements), which we'll introduce later.

For example, how many nodes can remain unread when the traversal finishes without a fault?
The following coprocedure verifies an upper bound of zero using the same list operations and axiom.

```mdx-code-block
<ExampleSources exampleId="lossy-list" sources={[{
  variantId: 'upper-bound', code: upperSource, downloadUrl: upperDownload,
  title: 'Unread nodes after a successful traversal',
  start: '@wp\ncoproc lossy_list_up', highlight: '1-4,7',
}]} />
```

For simplicity, we'll use Park induction again.
The invariant is now `0`.
Both branches preserve it, and it matches `len(l)` when the loop exits with an empty list.

Notice that we have changed the calculus annotation as well!
With [`@wp`](../proof-rules/approximations.md#calculus-annotations), Park induction gives an upper bound on the *least* fixed point of the loop.
Here, nonterminating executions contribute zero.
A fault also contributes zero because of `assert 0`, even if the list still contains unread nodes.
The bound therefore says nothing about the length of the list at the first fault.

## Conditioning

An observation restricts a probabilistic model to executions consistent with what we learned.
In HeyVL, `assert ?(observed)` removes the contribution of executions that violate an observation.
Conditional probabilities also require normalization by the retained probability.

[Conditioning on Queue Completion](./zoo/conditioning.mdx) bounds the expected number of processing rounds given that a queue empties before the server fails.
It verifies the successful runs' contribution and the observation probability, then divides to obtain the conditional bound.

## Verification Statements {#verification-statements}

In addition to HeyVL's "normal" programming constructs such as assignments `x = e`, `if (b) { ... } else { ... }`, Caesar has statements that are specific to program verification.
There are `assert` statements which add proof obligations, `assume` statements which allow to add assumptions, and nondeterministic choices.

The following sections introduce these statements and the operations they perform on expectations.
Proof rules use them to encode loop reasoning as loop-free verification problems.
For reference-level documentation, refer to the [HeyVL statements documentation](../heyvl/statements.md).

:::info

Our OOPSLA '23 paper <Citation {...references.oopsla} /> gives a formal treatment of HeyVL's verification statements.

:::

### Boolean Verification Statements

HeyVL's verification statements are quantitative generalizations of classical verification statements that can be found in deductive verifiers such as [Dafny](https://dafny.org/).
This means that when we only reason about Boolean properties, i.e. whether a property holds in certain states or not (as opposed to expected values of such predicates), then HeyVL's verification statements behave *exactly* as their qualitative (Boolean) counterparts.
We start with Boolean properties before introducing [*expectation-based reasoning*](#expectation-based-reasoning).

#### Embed Expressions

An embed [expression](../heyvl/expressions.md) `?(b)` takes a Boolean expression `b` and maps it to `∞` if `b` evaluates to `true` and to `0` otherwise.
It can be expressed by Iverson brackets `[b]` via `[b] * ∞`.

Thus, embed expressions *embed* Boolean expressions into the quantitative verification domain that Caesar uses where values are not just `false` and `true`, but everything from the real number `0` up to and including `∞`.

#### Boolean Assertions

A Boolean assertion is used to say that a predicate is true at this location.
For example,
```heyvl
assert ?(len(init_l) > 0)
```
will require that `len(init_l)` is at least one.

#### Boolean Assumptions

A Boolean assumption is used to instruct the verifier that a Boolean expression can be assumed to be true at this point without proof.
For example,
```heyvl
assume ?(len(init_l) == 1)
```
will assume that `len(init_l)` is one.
Executions that do not satisfy the Boolean expression are ignored by the verifier.

For example, consider this piece of code:
```heyvl
assume ?(len(init_l) == 1); assert ?(len(init_l) > 0)
```
The assertion will never fail since we assume in all executions that the assertion `len(init_l) == 1` is true and thus also `len(init_l) > 0` holds.

Note that `assume ?(false)` will assume `false`, i.e. everything following after this statement will verify.

### Expectation-Based Reasoning

An *expectation* assigns a nonnegative real number or infinity to each program state, using the specification type [`EUReal`](../stdlib/numbers.md#eureal).
For example, `len(l)` measures a list's length, while the Iverson expression `[len(l) == 0]` is `1` for an empty list and `0` otherwise.
The expected value of an Iverson expression gives a probability; the embed expression `?(b)` instead uses `0` and `∞` for Boolean verification.

Caesar works backwards from the `post`, transforming an expectation through each statement to obtain a verification condition at the start of the body.
A `proc` checks that `pre` is a lower bound on this condition; a `coproc` checks that it is an upper bound.
For loops, [calculus annotations](../proof-rules/approximations.md#calculus-annotations) such as `@wp` and `@ert` make the intended semantics explicit, and [proof-rule annotations](../proof-rules/) provide the corresponding proof obligations.

### Assumptions and Assertions

Let `f` be the verification condition for the statements that follow an assertion or assumption.
The quantitative statements transform it as follows:

* `assert e` produces `e ⊓ f`, the pointwise minimum of `e` and `f`.
* `assume e` produces `e ==> f`, the quantitative implication, which is `∞` where `e <= f` and `f` otherwise.

For example, `assert 0` makes the verification condition zero, as in the lossy list's crash branch.
With Boolean embeddings, `assert ?(b)` retains `f` when `b` holds and produces zero otherwise, while `assume ?(b)` retains `f` when `b` holds and produces infinity otherwise.
These are operations on proof obligations; an assumption does not itself establish that its expression holds.

The dual statements `coassert e` and `coassume e` use the pointwise maximum and coimplication, respectively.
See the [statement reference](../heyvl/statements.md#assert-and-assume) and [expression operators](../heyvl/expressions.md#expression-syntax) for the supported syntax.

### Havoc

The statement `havoc x` forgets the current value of `x` by taking the infimum of the following verification condition over all values of `x`'s type.
Thus, a lower bound established before `havoc x` must hold regardless of the value chosen for `x`.
It does not sample `x` from a probability distribution.

The dual statement `cohavoc x` takes a supremum instead.
Both forms accept several variables, for example `havoc x, y`.
Proof-rule encodings use these statements to reason about arbitrary values of variables modified by a loop or procedure call; see [Havoc](../heyvl/statements.md#havoc) and the [encoding of procedure calls](../heyvl/procs.md#assert-assume-understanding-of-procedure-calls).

### Nondeterministic Choice

Nondeterministic choices combine two branches without assigning probabilities to them.
Both branches are evaluated backwards from the same following verification condition:

* `if ⊓ { ... } else { ... }` takes the minimum of the two resulting conditions (demonic choice).
* `if ⊔ { ... } else { ... }` takes their maximum (angelic choice).
* `if + { ... } else { ... }` adds them (additive choice).

For example, establishing a lower bound before a demonic choice requires that bound to hold for both branches.
A probabilistic choice made with `flip(0.5)` instead combines the branches with weights of `0.5` each.
The [nondeterministic choice reference](../heyvl/statements.md#nondeterministic-choices) also lists alternatives to the Unicode syntax.

### Rewards

The statement `reward e` adds `e` to the following verification condition: working backwards from `f` yields `e + f`.
Rewards let you specify which operations contribute to the cost being measured.

In the [first example](./first-example.mdx), `reward 1` counts each coin flip, including the final heads.
The `@ert` annotation selects the expected runtime calculus.
Caesar charges only the specified rewards, and `post 0` adds no cost after the loop terminates.
Thus, `pre 2` asks Caesar to prove an upper bound of $2$ on the expected number of coin flips.

Caesar also accepts `tick` as an alias for `reward`.
See [Reward and Weigh](../heyvl/statements.md#reward-and-weigh) for the statement reference.

## Continue with the Examples

Read these examples in order:

1. [Geometric Loop](./zoo/geometric-loop.mdx) proves that the expected number of coin flips until the first heads is exactly $2$.
2. [One-Sided Random Walks](./zoo/one-sided-random-walks.mdx) distinguishes almost-sure termination, a finite expected number of loop iterations, and a numerical bound on that expectation.

For more problems and proof techniques, browse the [example gallery](./zoo.md).
