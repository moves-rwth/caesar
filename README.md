# <img src="website/static/img/laurel.svg" width="13" height="29" alt=""> Caesar

**[caesarverifier.org](https://www.caesarverifier.org/)** · [Playground](https://www.caesarverifier.org/playground/) · [Install Caesar](https://www.caesarverifier.org/docs/getting-started/installation/) · [Documentation](https://www.caesarverifier.org/docs/) · [Example Zoo](https://www.caesarverifier.org/docs/getting-started/zoo/)

Caesar is a deductive verifier for probabilistic programs.
It proves bounds on probabilities, expected runtimes, and resource usage.
It can also prove that a program terminates with probability one, even when the program has infinitely many states.

## Counting Coin Flips

We flip a fair coin until it shows heads.
The loop can run arbitrarily long, but Caesar verifies that we need **at most two coin flips on average**.

We write the program and its specification in [HeyVL](https://www.caesarverifier.org/docs/getting-started/heyvl-guide/), Caesar's verification language.

```heyvl
@ert
coproc geometric() -> (done: Bool)
    pre 2
    post 0
{
    done = false
    @invariant([!done] * 2)
    while !done {
        reward 1
        done = flip(0.5)
    }
}
```

With [`@ert`](https://www.caesarverifier.org/docs/proof-rules/approximations/#calculus-annotations), Caesar reasons about the expected cost of running the program.
Each `reward 1` counts one coin flip, including the final heads.
In this `coproc`, `pre 2` gives the upper bound we want to prove.

The [loop invariant](https://www.caesarverifier.org/docs/proof-rules/induction/) `[!done] * 2` bounds the expected number of *remaining* flips by two before the first heads and zero afterwards.
To check one iteration, Caesar counts one flip now and allows two more in expectation on tails.
This preserves the bound since $1 + \tfrac12 \cdot 2 = 2$.

### Verify the Example

- [Edit and verify the program in your browser](https://www.caesarverifier.org/playground/?example=geometric-runtime%2Fmain) without installing Caesar.
- In **VS Code**, set up the [Caesar extension](https://marketplace.visualstudio.com/items?itemName=rwth-moves.caesar), then open and save [`geometric-runtime.heyvl`](website/static/examples/geometric-runtime.heyvl).
- To use the **command line**, [download Caesar](https://github.com/moves-rwth/caesar/releases/latest), extract the binary, and add its directory to your `PATH`.
  Run the following command from the repository root.

  ```sh
  caesar verify website/static/examples/geometric-runtime.heyvl
  ```

  Caesar reports `geometric: Verified`.

The [walkthrough](https://www.caesarverifier.org/docs/getting-started/first-example/) shows how to adapt the bound and the invariant to a biased coin.

## How Caesar Works

Caesar translates the program, its specification, and your proof annotations into verification conditions in HeyLo, its quantitative logic.
It checks these conditions symbolically with the Z3 SMT solver, so a single proof can cover all possible inputs and arbitrarily many loop iterations.

- For loops, choose from [proof rules](https://www.caesarverifier.org/docs/proof-rules/) such as induction and optional stopping.
- If verification fails, [program slicing](https://www.caesarverifier.org/docs/caesar/slicing/) helps locate the failing proof obligation.
- For a subset of HeyVL, Caesar can [export a JANI model and run Storm](https://www.caesarverifier.org/docs/model-checking/).

## Citing Caesar

- For the verifier, cite [*Caesar: A Deductive Verifier for Probabilistic Programs*](https://doi.org/10.1007/978-3-032-32537-2_27) (CAV 2026, [preprint](https://arxiv.org/abs/2605.15827)).
- For HeyVL and its foundations, cite [*A Deductive Verification Infrastructure for Probabilistic Programs*](https://doi.org/10.1145/3622870) (OOPSLA 2023, [preprint](https://arxiv.org/abs/2309.07781)).

[BibTeX entries](https://www.caesarverifier.org/about/#cite-and-share) are available for both papers.

## Development and Feedback

See the [development guide](https://www.caesarverifier.org/docs/devguide/) to build Caesar and run the tests.
Caesar is available under the [MIT license](LICENSE).

Ask questions in [GitHub Discussions](https://github.com/moves-rwth/caesar/discussions), [report a bug](https://github.com/moves-rwth/caesar/issues), or contact [Philipp Schröer](mailto:phisch@cs.rwth-aachen.de) about research collaborations.
