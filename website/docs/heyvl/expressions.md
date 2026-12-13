---
description: HeyVL's expressions evaluate to a value in a state.
sidebar_position: 3
---

# Expressions

```mdx-code-block
import Citation from '@site/src/components/Citation';
import {references as sources} from '@site/src/data/references';

export const references = {
  oopsla: {
    ...sources.heyvl2023,
    href: "https://arxiv.org/pdf/2309.07781.pdf#page=5",
  },
  complete: {
    ...sources.expressiveLanguage2021,
    href: "https://dl.acm.org/doi/10.1145/3434320",
  },
};
```

HeyVL expressions can be used inside [specifications](./procs.md) and [statements](./statements.md) and evaluate to values in some program state.

## Expression Syntax

The syntax of expressions (`Expr`) consists of the following parts:

* [Quantifiers](#quantifiers):
  * `inf Ident: Type, Ident: Type. Expr`
  * `sup Ident: Type, Ident: Type. Expr`
  * `forall Ident: Type, Ident: Type. Expr`
  * `exists Ident: Type, Ident: Type. Expr`
  * Quantifier annotations such as [triggers](#triggers) are also allowed, e.g. `forall Ident: Type @trigger(Expr). Expr`
* Boolean Operators (returning [type `Bool`](../stdlib/booleans.md)):
  * Logical And: `Expr && Expr`
  * Logical Or: `Expr || Expr`
  * Equals: `Expr == Expr`
  * Less Than: `Expr < Expr`
  * Less Than or Equal: `Expr <= Expr`
  * Not Equal: `Expr != Expr`
  * Greater Than or Equal: `Expr >= Expr`
  * Greater: `Expr > Expr`
* Binary Lattice and Heyting Algebra Operators (on types [`Bool`](../stdlib/) and [`EUReal`](../stdlib/numbers.md#eureal)):
  * Binary Minimum/Infimum: `Expr ⊓ Expr` or `Expr \cap Expr`
  * Binary Maximum/Supremum: `Expr ⊔ Expr` or `Expr \cup Expr`
  * Implication: `Expr → Expr` or `Expr ==> Expr`
  * Coimplication: `Expr ← Expr` or `Expr <== Expr` <small>(note that this is **not** just a flipped version of the implication `→`, but rather its lattice-theoretic dual!)</small>
  * Comparison: `Expr ↘ Expr`
  * Cocomparison: `Expr ↖ Expr`
* Arithmetical Operators (c.f. [number types](../stdlib/numbers.md)):
  * Addition: `Expr + Expr`
  * Subtraction/Monus: `Expr - Expr`
  * Multiplication: `Expr * Expr`
  * Division: `Expr / Expr`
  * Modulo: `Expr % Expr`
  * [Exponentiation](../stdlib/powers.md) with `pow(Expr, Expr)`
* Other Expressions:
  * [Let Expressions and Substitutions](#let-expressions)
    * `let(Ident, Expr, Expr)`
    * `Expr[Ident -> Expr, ...]`
  * [Casts](#casts) `cast(Type, Expr)`
  * [If-Then-Else Expressions](#if-then-else): `ite(Expr, Expr, Expr)`
  * [Function Calls](domains.md): `Ident(Expr, ..., Expr)`
  * Negation: `!Expr`
  * Conegation: `~Expr`
  * Embed: `?Expr` (usually written with parentheses: `?(Expr)`)
  * Iverson: `[Expr]`
  * Parentheses: `(Expr)`
* Literals:
  * String Literals: text enclosed by `"` characters (regular expression: `"[^"]*"`). <small>Note that Caesar does not support a proper `String` type yet.</small>
  * Integers: given by regular expression `[0-9]+` (default type: `UInt`)
  * Decimals: given by regular expression `[0-9]+\.[0-9]+` (default type: `UReal`)
  * Boolean Constants: `true` and `false`
* Identifiers (`Ident`) such as `x`, `x_1`, and `x'` start with a letter or `_`.
  After the first character, digits (`0` to `9`) and apostrophes (`'`) are also allowed.
  HeyVL accepts ASCII and Fraktur letters, the Greek capitals `ΓΔΘΛΞΠΣΦΨΩ`, and unaccented lowercase Greek letters except omicron.

HeyVL also accepts `≤` for `<=`, `≥` for `>=`, `≠` for `!=`, `∧` for `&&`, `∨` for `||`, `¬` for `!`, `∀` for `forall`, and `∃` for `exists`.

Types (`Type`) are types from Caesar's [standard library](../stdlib/) and user-defined types from [domains](domains.md).

## Operator Precedence and Associativity

From tightest (top) to loosest (bottom):

| Level | Operators / Forms | Associativity |
| --- | --- | --- |
| 0 | `let`, `ite`, `cast`, calls, literals, variables, parentheses, `[e]`, `e[x -> v]`, `!`, `~`, `?` | n/a |
| 1 | `*`, `/`, `%` | left |
| 2 | `+`, `-` | left |
| 3 | `⊓` (`\cap`), `⊔` (`\cup`) | left |
| 4 | `<`, `<=`, `>=`, `>` | non-associative |
| 5 | `==`, `!=` | non-associative |
| 6 | `&&` | left |
| 7 | `\|\|` | left |
| 8 | `→` (`==>`), `←` (`<==`), `↘`, `↖` | right |
| 9 | `inf`, `sup`, `exists`, `forall` | binder (loosest) |

Substitution binds more tightly than prefix and binary operators.
For example, `x + x[x -> 1]` gives `x + 1`, while `(x + x)[x -> 1]` gives `1 + 1`.

:::info Transition Period
Operator precedence was changed with [Caesar 4.0](/blog/2026/03/14/caesar-4-0).
Compared to older Caesar versions:

 * `+`, `-`, `*`, `/`, `%`, and `&&` now parse left-associatively (instead of right-associatively).
 * `↘`/`↖` moved to the looser implication level with `→`/`←` (instead of binding tighter than `&&`/`||`).
 * `<`, `<=`, `>`, `>=`, `==`, and `!=` are now non-associative.

For migration safety, Caesar rejects expressions whose meaning would differ between old and new precedence unless you add explicit parentheses (e.g. `n - i + x` or `3 / 5 * x`).
During migration, you can choose parser behavior explicitly via `--parser new|old|both` (default: `both`), but this compatibility option is temporary and will be removed in a future release.

Examples of changed parses:

 * `n - i + x` parses as `(n - i) + x` (not `n - (i + x)`).
 * `3 / 5 * x` parses as `(3 / 5) * x` (not `3 / (5 * x)`).
 * `a ==> b && c` parses as `a ==> (b && c)` (not `(a ==> b) && c`).

Examples that are rejected unless parenthesized:

 * `a < b < c` (relational operators are non-associative).
 * `a == b == c` (`==` is non-associative).
 * `a != b != c` (`!=` is non-associative).

:::

When in doubt, use explicit parentheses to avoid ambiguity.
The most precise grammar specification can be found in Caesar's source code ([`src/front/parser/grammar.lalrpop`](https://github.com/moves-rwth/caesar/blob/main/src/front/parser/grammar.lalrpop)).


## Semantics and Under-Specified Expressions

In our paper on HeyVL <Citation {...references.oopsla} locator="§2" />, we give a formal semantics for *HeyLo*, our logic for reasoning about expected values.
HeyLo includes operators such as `==>`, `<==`, `!`, `~`, `?(e)`, and more.
Caesar's expressions are a superset of HeyLo.
In particular, the paper explains in detail the lattice and Heyting algebra operators that Caesar supports.

Note that some operations are not fully specified (*under-specified*).
The division and remainder operators (`Expr / Expr` and `Expr % Expr`) are not fully defined for all values.
Caesar translates these operators directly to SMT, where the SMT solver may assign arbitrary interpretations to e.g. divisions by zero.
You can find more information in the [Z3 documentation on division](https://microsoft.github.io/z3guide/docs/theories/Arithmetic/#division).

The `-` operator is always fully defined in Caesar.
On unsigned types such as `UInt`, it corresponds to *monus*, i.e. truncating subtraction that is always at least `0`.
On signed types such as `Int`, it corresponds to the usual subtraction.

## If-Then-Else

The `ite` built-in function allows to choose one of two expressions based on the result of a Boolean expression.
For example:
```heyvl
var x: UInt = ite(true, 32, 64);
```
The first parameter is the Boolean expression.
If it evaluates to `true`, the result of evaluating the second expression is returned.
Otherwise, the third expression is evaluated.

## Let Expressions and Substitutions {#let-expressions}

The expression `let(x, v, e)` evaluates `e` with the local variable `x` bound to the value of `v`.
Caesar infers the type of `x` from `v`.
For example, `let(x, 2, x + 1)` evaluates to `3`.

The substitution `e[x -> v]` replaces each free occurrence of `x` in `e` with `v`.
For example, `(x + 1)[x -> 2]` gives `2 + 1`.
For a single variable, `e[x -> v]` is equivalent to `let(x, v, e)`.

Several replacements in one pair of brackets form a **simultaneous substitution**.
Each right-hand side uses the values in scope before the substitution.
Separate pairs of brackets apply substitutions from left to right.

| Expression for `x` and `y` of type `UInt` | Result |
| --- | --- |
| `(x < y)[x -> y, y -> x]` | `y < x` |
| `(x < y)[x -> y][y -> x]` | First `y < y`, then `x < x` |

## Casts

The expression `cast(T, e)` converts the value of `e` to type `T`.
Caesar permits the same [numeric conversions](../stdlib/numbers.md) that it can perform implicitly.

For example, `cast(Int, 0) - 1` evaluates to `-1` because the subtraction uses `Int`.
In `cast(Int, 0 - 1)`, the subtraction uses `UInt` and gives `0` before the cast.

## Quantifiers

HeyVL features Boolean and quantitative quantifiers: `forall`, `exists`, `inf`, `sup`.
For example:
```heyvl
forall x: Int, y: UInt. x == y || x != y
```

### Triggers

We also support *triggers* for the Boolean quantifiers via annotations.
They are patterns that will instruct the SMT solver to instantiate quantifiers if the pattern is found in the current list of terms it maintains.
For example:
```heyvl
forall list: []Int @trigger(len(list)). len(list) >= 0
```

*Multi-patterns* are also supported, by writing a comma-separated list inside the `@trigger` annotation:
```heyvl
forall list: []Int @trigger(len(list), len(list)). len(list) >= 0
```

For more information on how triggers/patterns work in general, see the [Z3 User Guide](https://microsoft.github.io/z3guide/docs/logic/Quantifiers/#patterns) and the [Dafny documentation](https://dafny.org/latest/DafnyRef/DafnyRef#sec-trigger).


## Relative Completeness

Caesar's expression syntax is based on the expressive assertion language for probabilistic verification <Citation {...references.complete} />.
In theory, *expressiveness* means that for many programs and properties, we know that we can express *all* pre-expectations and invariants in the expression syntax when a post-expectation is written in that syntax.

Formally, we have that the [weakest pre-expectation calculus](../proof-rules/approximations#calculus-annotations) `wp` is *relatively complete* with respect to this language, which means that `wp[P](post)` is effectively constructible for all programs `P` and expectations `post` in their syntax.

Their syntax includes enough constructs to specify many interesting properties, such as termination probabilities or the distribution over final states, even including stuff like harmonic numbers.
See <Citation {...references.complete} href="https://dl.acm.org/doi/pdf/10.1145/3434320#page=26" locator="§12" /> for more details.

Of course, this does not mean that all of these verification problems are decidable.
It just means that in theory, the undecidable part is *only* in the final inequality check `pre <= wp[P](post)` instead of the computation of `wp[P](post)`.
[The section on SMT theories and incompleteness](../caesar/debugging.md#incompleteness) specifies which of these inequalities are actually decidable with Caesar.
