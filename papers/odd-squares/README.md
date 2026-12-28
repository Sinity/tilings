# Odd squares among the even ones

[Paper (PDF)](odd-squares.pdf) · [Source](odd-squares.tex) · [Finite tests](programs/check.py)

Take one square of every even side and add *k* odd ones, all different. When do they tile the plane without gaps?

**Theorem 1.** Let *A* be a set of *k* odd numbers.

- For *k* = 0, 1, 3 or infinitely many, *A* always fits.
- For even *k* ≥ 2, *A* can only fit if it splits into two sets with the same sum. So two odd squares never fit. For even *k* ≥ 4 almost all sets that split in this way do fit.
- All sets of five odd numbers fit, with at most finitely many exceptions. For odd *k* = 2*j* + 1 ≥ 5 it is enough that *j* − 1 of the numbers are larger than a constant.
- For every *k* ≠ 2 some set of *k* odd numbers fits.

This answers two questions of Berkoff, Henle, McDonough and Wesolowski ([2011](https://www.squaring.net/sq/stp/IJCGApaper.pdf#page=13)) and proves their conjecture on the numbers *k*. The paper also has a sharper result for four odd numbers (Theorem 2), one very thin set of even squares that is enough for every infinite set of odd ones (Theorems 3 and 4), and the case of three odd squares in a finite rectangle (Theorem 5).

This paper replaces two earlier ones. Both stay where they are.

| Earlier paper | Now |
|---|---|
| [*Three odd tiles*](../three-odd-tiles/) | Theorem 1(a) for *k* = 3, Theorems 5 and 6 |
| [*A sparse supply of even squares*](../sparse-even-squares/) | Theorems 3 and 4 |

## What Lean proves

Only these parts are in Lean, with the axioms `propext`, `Classical.choice` and `Quot.sound`. **All other statements have written proofs.**

| Statement | Lean |
|---|---|
| Theorem 1(a) for *k* = 3 | `ThreeOddTiles.plane` in [`Check/ThreeOddTiles.lean`](../../Check/ThreeOddTiles.lean) |
| Theorem 5(a), for tilings of unit cells, and the lower bound in 5(c) | `reduction`, `necessary`, `many_exceptions` in the same file |
| Theorem 5(b), if Theorem 6 holds | `few_exceptions` in the same file. Theorem 6 is a hypothesis there |
| The two filling theorems that the constructions use | `StrongCheck.lemma_2` in [`Check/StrongFilling.lean`](../../Check/StrongFilling.lean), `MoreTilingsCheck.theorem_M_finitely_many` in [`Check/MoreTilings.lean`](../../Check/MoreTilings.lean) |
| Lemma 3, for tilings of integer cells | `Tiler28.sideGap`, `Tiler28.exhaustion` in [`Rectangle.lean`](programs/lean/Rectangle.lean) |

A separate AI session of the same model family read all proofs, rebuilt these Lean files from source and ran the programs. No human mathematical review is claimed.

## Checking it

```sh
lake exe cache get                                                            # in the main folder
lake build Check.StrongFilling Check.ThreeOddTiles Check.MoreTilings          # prints the axiom reports
bash papers/odd-squares/programs/replay.sh                                    # about ten seconds
```

To build the paper, run `pdflatex odd-squares.tex` three times in this folder.

## Contributions

Sinity directed the project. OpenAI Codex agents found most of the arguments and wrote most of the Lean proofs. Anthropic Claude completed the Lean proofs, wrote the papers and checked the arguments.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
