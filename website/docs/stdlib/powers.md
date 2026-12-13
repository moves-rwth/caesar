---
description: Exponentiation with integer and real bases and nonnegative exponents.
sidebar_position: 2.5
---

# Exponentiation

```mdx-code-block
import Citation from '@site/src/components/Citation';
import {references} from '@site/src/data/references';
```

The built-in function `pow(x, y)` computes $x^y$ for a nonnegative exponent $y$.

## Usage

```heyvl
func pow(x: UInt, n: UInt): UInt
func pow(x: Int, n: UInt): Int
func pow(x: UReal, n: UInt): UReal
func pow(x: Real, n: UInt): Real
func pow(x: UReal, y: UReal): UReal
```

For a `UInt` exponent, the result has the same type as the base.
For example, `pow(2, n)` has type `UInt` and `pow(0.5, n)` has type `UReal` for `n: UInt`.

For a `UReal` exponent, the base must have type `UReal` or `UInt`.
Caesar automatically [converts](./numbers.md) a `UInt` base to `UReal`.

Fractional exponents let you express roots.
For example, `pow(x, 0.5)` computes the square root of `x` and `pow(8, 1 / 3)` computes the cube root of eight.

An exponent of zero gives one, including $0^0 = 1$.
For every positive exponent $y$, $0^y = 0$.

To express $2^{-n}$ for `n: UInt`, write `pow(0.5, n)`.
In `pow(2, 0 - n)`, [unsigned subtraction](../heyvl/expressions.md#semantics-and-under-specified-expressions) makes the exponent zero.

## Example

In [Zeroconf](../getting-started/zoo/zeroconf.mdx), each probe is lost independently with probability $p$.
The probability of losing all $n$ probes is $p^n$.
Caesar verifies that this probability is at most one and that each additional probe multiplies it by $p$.

```heyvl
proc loss(p: UReal, n: UInt) -> ()
    pre ?(p <= 1)
{
    assert ?(pow(p, n) <= 1)
    assert ?(pow(p, n + 1) == p * pow(p, n))
}
```

## SMT Encoding

For integer bases and exponents, Caesar uses [SMT-LIB's `**`](https://smt-lib.org/theories-Ints.shtml).
[Z3's integer exponentiation solver](https://github.com/Z3Prover/z3/pull/11211) uses induction, bounds and monotonicity to reason about symbolic exponents <Citation {...references.swine2025} locator="§4.2" />.

Caesar also uses integer powers for constant fractions with a `UInt` exponent.
For example, Caesar translates `pow(0.9, n)` to the same expression as `pow(9, n) / pow(10, n)`.
The division is real and the denominator is always positive.
This translation applies when the base simplifies to a nonintegral fraction whose reduced numerator and denominator fit in signed 64-bit integers.

For all other powers, Caesar uses Z3's real exponentiation operator `^`.
The [version of Z3 bundled with Caesar](https://github.com/Philipp15b/z3/commit/3af622cdf0e78159271232fea8c4573a8d73acdc) supports two additional rules for real powers.

- If $0 \le x \le 1$ and $y \ge 0$, then $x^y \le 1$.
- If $x \ge 0$ and $y \ge 0$, then $x^{y+1} = x \cdot x^y$.

Z3 applies the second rule to powers of the same base that already occur in the verification condition.

## Limitations

Z3 may time out on formulas involving powers.
It can help to verify an intermediate identity in a separate procedure, as in the [Slow Dice Roller](../getting-started/zoo/fast-dice-roller.mdx#slow-dice-roller).
You can also [define powers recursively](../heyvl/domains.md#definitional-functions) to control [how often Caesar unfolds the definition](../caesar/debugging.md#function-encodings-and-limited-functions).
A user-defined function named `pow` shadows all built-in overloads.
