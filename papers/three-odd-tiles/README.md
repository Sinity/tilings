# Three odd tiles

> This paper is now part of [*Odd squares among the even ones*](../odd-squares/), which treats any number of odd squares. This page and the PDF stay as they were.

[Paper (PDF)](three-odd-tiles.pdf) · [Statements with proofs](../../Check/ThreeOddTiles.lean) · [Statements only](../../Challenge/ThreeOddTiles.lean) · [Provenance](formalization.yaml)

Take three different odd numbers. Can the plane be tiled by different squares, of which exactly three have an odd side, namely these three? Berkoff, Henle, McDonough and Wesolowski found such a tiling for 3, 5 and 11 and [asked in 2011](https://www.squaring.net/sq/stp/IJCGApaper.pdf#page=13) whether any three odd numbers will do. They will. In a finite rectangle the answer is different, and we determine up to constant factors how often it is no.

**Theorem 1.** For all odd *a* < *b* < *c* the squares of sides *a*, *b*, *c*, 2, 4, 6, 8, …, one of each, tile the plane.

**Theorem 2.** Some rectangle can be tiled by different squares whose odd sides are exactly *a*, *b*, *c* if and only if two rectangles, of sizes (*b*−*a*)/2 × (*c*+*a*)/2 and (*c*−*a*)/2 × (*b*+*a*)/2, can be tiled with no side used twice. If so, then (*b*−*a*)² ≥ 2*c*.

**Theorem 3.** For every odd *c* at least ⌊*c*/16⌋·⌊√*c*/4⌋ triples with largest number *c* do not occur in a rectangle.

**Theorem 4.** There is a constant *C* such that *a*, *b*, *c* occur in a rectangle whenever (*b*−*a*)² ≥ *Cc*. So the number of triples in Theorem 3 is of the order *c*^(3/2).

**Theorem 5.** Two rectangles whose sides are large, and whose longer sides are at most a small constant times the square of the shorter side, can be tiled together by squares with integer sides so that no side is used twice.

Lean has checked Theorems 1 to 3, and that Theorem 5 implies Theorem 4. **The proof of Theorem 5 is a written proof, not formalized**, and so Theorem 4 is not formalized either.

An example for a rectangle is 1, 129, 131, from a dissection that Bouwkamp published in 1947.

## What Lean checks

[`Check/ThreeOddTiles.lean`](../../Check/ThreeOddTiles.lean) defines everything from scratch, with Mathlib definitions only, and prints the axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Lean name | Statement |
|---|---|
| `plane` | Theorem 1. The closed squares cover the real plane, their interiors are disjoint, all corners are integer points, and only finitely many squares meet any bounded box. |
| `reduction` | Theorem 2, first part. |
| `necessary` | Theorem 2, second part, and the inequality (3) of the paper. |
| `example_` | 1, 129, 131 occur in a rectangle. |
| `many_exceptions` | Theorem 3. |
| `few_exceptions` | If Theorem 5 holds, then so do Theorem 4 and the upper bound for the number of exceptions. Theorem 5 is a hypothesis here. |

A tiling of a rectangle is given in Lean by integer corners, and every unit cell of the rectangle lies in exactly one square.

The proofs are in [`ThreeOdd/`](../../ThreeOdd/). `Plane.lean` places the three odd squares, surrounds them by two sequences of even squares, and fills the rest with a theorem from [One square of each size](../one-square-of-each-size/). `Rectangle.lean` needs only Mathlib.

## Checking it

In the main folder of the repository:

```sh
lake exe cache get
lake build Check.ThreeOddTiles   # prints the axiom report
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config papers/three-odd-tiles/comparator.json
```

Comparator accepted the six statements against [`Challenge/ThreeOddTiles.lean`](../../Challenge/ThreeOddTiles.lean), which needs only Mathlib, with Lean's own kernel and with the independent checker NanoDa (28 December 2026, 19 minutes, 4.2 GiB).

To build the paper, run `pdflatex three-odd-tiles.tex` twice in this folder.

## Contributions

Sinity directed the project. OpenAI Codex agents (GPT-6.3 Astra) found the arguments and wrote most of the Lean proofs. Claude (Opus 5.6, Anthropic) completed the Lean proofs, wrote the paper and checked the arguments. The theorem that fills the rest of the plane rests on the project [Consecutive squares in disjoint rectangles](../consecutive-squares/), where OpenAI Codex and Claude agents developed the mathematics and Codex agents wrote the Lean proof, which adapts files from [Left to Solve](https://lefttosolve.com). No human mathematical review is claimed.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
