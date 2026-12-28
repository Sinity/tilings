# More tilings by different squares

[Paper (PDF)](more-tilings.pdf) · [Statements](../../../Check/MoreTilings.lean) · [Proof](../../../MoreTilings.lean) · [Hexagon 2612.06348](https://hexagonmath.org/2612.06348) · [Diderot](https://projectdiderot.com/papers/0bcc324f-5978-43e7-9d20-3e0d552fe175)

**The paper is now part of [One square of each size](../../one-square-of-each-size/)** ([Hexagon 2612.06070](https://hexagonmath.org/2612.06070)). Theorems 1 to 4 below are Theorems 9 to 12 there, and Theorems 5 to 8 in [version 9](../one-square-v9/).

The plane, the half-plane and the quarter-plane can be tiled with exactly one square of each side 1, 2, 3, … This project answers four further questions about tilings by squares with different integer sides. All four theorems of the paper are verified in Lean 4 with Mathlib, with squares at integer positions. Only in Theorem 1 does the paper claim more: there an enlarged region with an end that is a half-strip cannot be tiled by different squares at any positions. With squares at any real positions it is `theorem_D_real` in [`Check/RealPositions.lean`](../../../Check/RealPositions.lean).

| Paper | Statement | Lean name |
|---|---|---|
| Theorem 1 | An unbounded region bounded by finitely many horizontal and vertical edges with integer end points, scaled by any large integer, can be tiled with one square of each side 1, 2, 3, … if and only if no end of the region is a half-strip. | `theorem_D` |
| Theorem 2 | Quarter-planes, and the plane, can be tiled so that the side *n* occurs exactly *f*(*n*) times, for every *f* with values 0, 1, 2, …, ∞ that has few zeros. | `theorem_M_quarter_planes`, `theorem_M_finitely_many`, `theorem_M_plane` |
| Theorem 3 | Every closed surface glued from *k* squares of side *L* ≥ *C* *k* (log 2*k*)<sup>21</sup> can be tiled by different squares so that no line across a face and no glued edge consists of sides of tiles. | `theorem_S` |
| Theorem 4 | For ε > 0 and all large *n*, every square of side *L* ≥ (1 + ε) *n*<sup>3/2</sup>/√3 can be tiled by different squares, among them the squares of sides 1, …, *n*. If *L* ≤ *n*<sup>1.51</sup>, at most 4000 *n*<sup>0.95</sup> other squares are needed. | `theorem_E` |

[`Check/MoreTilings.lean`](../../../Check/MoreTilings.lean) states them in inequalities between coordinates and prints the axioms (`propext`, `Classical.choice`, `Quot.sound`). The definitions for surfaces are in [`MoreTilings/SurfaceStatement.lean`](../../../MoreTilings/SurfaceStatement.lean), a short file without proofs. [`MoreTilings.lean`](../../../MoreTilings.lean) lists where each part is proved.

## Checking it

In the main folder of the repository:

```sh
lake exe cache get
lake build Check.MoreTilings   # prints the axiom report
```

Lean and Mathlib are pinned at 4.37.1. The Lean files of [One square of each size](../../one-square-of-each-size/) supply the filling lemma. After Mathlib, the build takes about 3 minutes and 2.2 GB of memory on our own machine. Comparator compared the statements with [`Challenge/MoreTilings.lean`](../../../Challenge/MoreTilings.lean) and accepted the proofs with the Lean kernel and NanoDa; see [One square of each size](../../one-square-of-each-size/#checking-it).

`python3 -I figures.py` checks the grid block on the left of Figure 3 in exact arithmetic and draws the figure. To build the paper, run `pdflatex more-tilings.tex` twice in this folder.

## Contributions

Sinity directed the project. Anthropic Claude agents found the arguments, wrote the programs, the Lean proof and the paper, and checked each other's work. No human mathematical review is claimed.

Licence: [Apache-2.0](../../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../../NOTICE)).
