# One square of each size, version 9

> [Version 10](../../one-square-of-each-size/) replaces this edition and joins it with three other papers. Theorems 1 to 4 below are now Theorems 1, 3, 5 and 6, and Theorems 5 to 8 are Theorems 9 to 12. The rest of this page is unchanged.

[Paper, version 9 (PDF)](one-square-v9.pdf) · [Statements with proofs](../../../Check/OneSquare.lean) · [Statements only](../../../Challenge/OneSquare.lean) · [Provenance](../../one-square-of-each-size/formalization.yaml)

[Hexagon 2612.06070](https://hexagonmath.org/2612.06070) · [Diderot](https://projectdiderot.com/papers/4faa54ce-d9e2-42f8-8557-bd189431d2f3) · [Palomar registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000097&version=1). Since version 6 the paper has the title *One square of each size, and other tilings by different squares*. It contains the paper *More tilings by different squares*, whose Theorems 1 to 4 are now Theorems 5 to 8; their Lean statements are in [`Check/MoreTilings.lean`](../../../Check/MoreTilings.lean), with a [table](../more-tilings/). Version 8 improved the bounds in Theorems 3, 4, 6 and 7 ([below](#the-bounds-with-logarithms)); version 9 says that these bounds, and two statements for real positions, are now proved in Lean. Version 4 says that space cannot be filled with cubes of different integer sides, as Dawson proved in 1984; earlier versions treated this as open. Version 3 cites the proof that in no tiling of the plane by different squares are the squares 1, …, *n* connected for all *n* ≤ 25 at once (now [19 instead of 25](../../connected-squares/)); version 2 added four further claims proved in Lean.

You have one square tile of side 1, one of side 2, one of side 3, and so on forever. Can you cover a quarter of the plane with them, using every tile, with no gaps and no overlaps?

**Yes.** Frederick and James Henle [showed in 2008](https://www.squaring.net/sq/stp/stp.pdf) that the whole plane can be covered in this way. They asked whether a half-plane or a quarter-plane can be covered too, and [in 2015](https://www.squaring.net/sq/stp/113.pdf#page=16) they still did not know. Both can.

<p align="center"><img src="../../one-square-of-each-size/quarter-plane.svg" width="420" alt="The first four steps. A square board in the corner doubles again and again, and the tiles 1, 2, 3 and 4 sit in the middle of new regions"></p>

The plan of the proof. At every step the finished board doubles. The smallest tile not yet used goes into the middle of one of the new squares, and every other region is cut into many different tiles that have not been used. The drawing is not to scale: the first board is so large that tiles 1 to 4 would be invisible in it, and the proof does not say how large it must be.

## What is proved

[`Check/OneSquare.lean`](../../../Check/OneSquare.lean) states everything directly, almost always in plain inequalities between coordinates. This is the quarter-plane:

```lean
theorem quarter_plane : ∃ x y : ℕ → ℕ, ∀ u v : ℕ,
    ∃! n, 1 ≤ n ∧ x n ≤ u ∧ u < x n + n ∧ y n ≤ v ∧ v < y n + n
```

The square of side *n* sits at the point (*x n*, *y n*), and every unit cell (*u*, *v*) lies in exactly one square.

| Lean name | Statement |
|---|---|
| `theorem_1` | One set of squares with sides 1, 2, 3, … tiles *r* quarter-planes at once, for every *r* ≥ 1. The squares 1, …, *n* stay within *C n*^(37/24) of the corners. |
| `quarter_plane`, `half_plane` | The quarter-plane and the half-plane. |
| `plane_with_extra_square` | The plane, with one extra square of any real side *s* > 0. (The statement also allows *s* = 0; the extra square is then empty, and the squares 1, 2, 3, … tile the plane alone.) |
| `theorem_2` | One square of each positive rational side, at rational positions, tiles *r* quarter-planes at once, for every *r* ≥ 1. There is no growth bound here. |
| `rational_half_plane` | The half-plane with one square of each positive rational side. |
| `two_slit_planes` | Two planes slit along a ray and glued crosswise, tiled with one square of each side 1, 2, 3, … |
| `theorem_3` | Any set *F* of sides up to *n* is the exact set of small tiles in a tiling of a square by different squares, for every outer side *L* ≥ *C n*^(37/24). |
| `theorem_3_exponent` | No exponent below 3/2 works in Theorem 3. |
| `duijvestijn` | Duijvestijn's example: 21 different squares tile the square of side 112. |
| `corollary` | The positive integers split into finite sets, each with at least two elements, such that the squares with sides in each set tile a square. |
| `theorem_4` | A tiling of the plane in which the squares 1, …, *n* lie in a square of side *C n*^(37/24). It can be laid one square at a time, each touching an earlier one, with the largest side used at most *C s*^(25/24), where *s* is the smallest side not yet used. |
| `theorem_4_lower_bound` | In every such tiling whose squares have integer corners, a rectangle with integer corners that contains the squares 1, …, *n* has perimeter at least 2*n*^(3/2). For all real positions this is `theorem_4_lower_bound_real` below. |
| `lemma_1` | Several rectangles of similar size are tiled at once by different squares that avoid a given finite set *X* of sides. |
| `lemma_2` | Several equal squares are tiled at once by different squares that include every side of a given set *F*. Only the sides outside *F* must avoid *X*. |

Two statements about every tiling are proved for squares at any real positions, in [`Check/RealPositions.lean`](../../../Check/RealPositions.lean) (namespace `RealCheck`). There squares are closed sets in the plane whose interiors are disjoint:

| Lean name | Statement |
|---|---|
| `theorem_D_real` | Theorem 5: for an infinite region of unit cells with finitely many edges are equivalent that no end is a half-strip, that every large scaled copy can be tiled by one square of each side 1, 2, 3, …, and that some scaled copy can be tiled by squares of different integer sides. |
| `theorem_4_lower_bound_real` | The lower bound in Theorem 4: a rectangle with sides parallel to those of the squares that contains squares of sides 1, …, *n* without overlap has perimeter at least 2*n*^(3/2). |

The other names are in the namespace `OneSquareOfEachSize`. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used, with no `sorry` and no `native_decide`.

`theorem_1` is proved by the construction in Section 3 of [version 7 of the paper](https://github.com/Sinity/one-square-of-each-size/blob/9090582/paper/one-square-of-each-size.pdf), which also gives the growth bound. The shorter doubling proof in Section 1 is formalized separately, as `SquareTilings.quarter_planes_by_doubling` in [`Doubling.lean`](../../../SquareTilings/Doubling.lean).

In `two_slit_planes` the glued surface is modelled by the complex numbers *w*, where *w* lies above the point *w*² of the plane. That this is the surface obtained by cutting and gluing two planes is explained in the paper and not proved in Lean.

## The bounds with logarithms

Version 8 of the paper improves the bounds in Theorems 3, 4, 6 and 7 with a stronger filling lemma (Lemmas 2 and 3 of the paper). All of this is in Lean:

| Paper | Lean name | Statement |
|---|---|---|
| Lemma 2 | `StrongCheck.lemma_2` | *k* rectangles with sides between *N*/4 and 4*N* are tiled at once by different squares that avoid a set *X*, if *N* is large and \|*X*\| + *C k* (log *N*)^8 ≤ *N*/(*C* (log *N*)^13). |
| Lemma 3 | `StrongCheck.lemma_3` | One rectangle with shorter side *N* and longer side at most (3 + 1/log *N*)*N*. |
| Theorem 3 | `StrongCheck.theorem_3` | As `theorem_3` above, for every *L* ≥ *C n*^(3/2) (log 2*n*)^21. |
| Theorem 4 | `StrongCheck.theorem_4` | As `theorem_4` above, with a square of side *C n*^(3/2) (log 2*n*)^21 and largest side used *C s* (log 2*s*)^21. |
| Theorem 6 | `theorem_M_quarter_planes`, `theorem_M_finitely_many`, `theorem_M_plane` | At most *N*/(log *N*)^14 sides up to *N* may be left out. |
| Theorem 7 | `theorem_S` | *L* ≥ *C k* (log 2*k*)^21 for a surface glued from *k* squares. |

The first four are in [`Check/StrongFilling.lean`](../../../Check/StrongFilling.lean), the others in [`Check/MoreTilings.lean`](../../../Check/MoreTilings.lean). The exponents 3/2 and 1 in Theorem 4 cannot be lowered. We do not know whether the logarithms are needed. `lemma_2` in the first table is Lemma 2 of version 7.

## Checking it

In the main folder of the repository:

```sh
lake exe cache get
lake build Check.OneSquare   # prints the axiom report
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config papers/one-square-of-each-size/comparator.json
lake comparator --config papers/one-square-of-each-size/comparator-real-positions.json
lake comparator --config papers/one-square-of-each-size/comparator-strong-filling.json
lake comparator --config papers/one-square-of-each-size/comparator-more-tilings.json   # with theorem_D_real
```

Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module. Comparator accepted the statements of all four commands with the Lean kernel and NanoDa, each in two to eight minutes with at most 5.8 GiB. In the repository this paper had before, a third kernel, con-ron, also accepted the fifteen statements of the first command. All this was done on our own machine, so it is not an independent rebuild.

`python3 figure_square.py` checks the squared square in Figure 2 of the paper and prints its drawing commands.

The new part of the proof is in [`SquareTilings/`](../../../SquareTilings/), about 3,100 lines with the statement file. [`SquareTilings.lean`](../../../SquareTilings.lean) has a table that says where each statement of the paper is proved. [`ConsecutiveSquares.lean`](../../../ConsecutiveSquares.lean), the Lean proof of our earlier paper [Consecutive squares in disjoint rectangles](../../consecutive-squares/), supplies the lemma that fills one rectangle and avoids given sides.

## Earlier work

Emma Hartman's undergraduate thesis [*Tiling the half-plane with squares of integral sides*](https://web.archive.org/web/20211208030317/https://digitalrepository.wheatoncollege.edu/handle/11040/23889) (Wheaton College, Massachusetts, 2014) tiles the half-plane by different squares in two ways that do not use every integer side. It leaves open whether one square of each side can be used.

## Contributions

Sinity directed the project. Claude agents (Anthropic) found the arguments, checked them, wrote the Lean proof and the paper. The filling lemma rests on the consecutive-squares project, where OpenAI Codex and Claude agents developed the mathematics and Codex agents wrote the Lean proof, which adapts files from [Left to Solve](https://lefttosolve.com) (see [NOTICE](../../../NOTICE)). No human mathematical review is claimed.

Licence: [Apache-2.0](../../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../../NOTICE)).
