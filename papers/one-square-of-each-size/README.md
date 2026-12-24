# One square of each size

[Paper, version 8 (PDF)](paper/one-square-of-each-size.pdf) · [Statements: `Check.lean`](Check.lean) · [Statements without proofs: `Challenge.lean`](Challenge.lean) · [Provenance](formalization.yaml)

[Hexagon 2612.06070](https://hexagonmath.org/2612.06070) · [Diderot](https://projectdiderot.com/papers/a293835b-d10b-4e04-bef6-1caeef0d5c74) · [Palomar registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000097&version=1). Since version 6 the paper has the title *One square of each size, and other tilings by different squares*. It contains the paper *More tilings by different squares*, whose Theorems 1 to 4 are now Theorems 5 to 8; their Lean proofs are in [more-square-tilings](https://github.com/Sinity/more-square-tilings). Version 8 improves the bounds in Theorems 3, 4, 6 and 7 by a written proof that is not in Lean (see [below](#better-bounds-in-the-paper)). Version 4 says that space cannot be filled with cubes of different integer sides, as Dawson proved in 1984; earlier versions treated this as open. Version 3 cites the proof that in no tiling of the plane by different squares are the squares 1, …, *n* connected for all *n* ≤ 25 at once; version 2 added four further claims proved in Lean.

You have one square tile of side 1, one of side 2, one of side 3, and so on forever. Can you cover a quarter of the plane with them, using every tile, with no gaps and no overlaps?

**Yes.** Frederick and James Henle [showed in 2008](https://www.squaring.net/sq/stp/stp.pdf) that the whole plane can be covered in this way. They asked whether a half-plane or a quarter-plane can be covered too, and [in 2015](https://www.squaring.net/sq/stp/113.pdf#page=16) they still did not know. Both can.

<p align="center"><img src="paper/quarter-plane.svg" width="420" alt="The first four steps. A square board in the corner doubles again and again, and the tiles 1, 2, 3 and 4 sit in the middle of new regions"></p>

The plan of the proof. At every step the finished board doubles. The smallest tile not yet used goes into the middle of one of the new squares, and every other region is cut into many different tiles that have not been used. The drawing is not to scale: the first board is so large that tiles 1 to 4 would be invisible in it, and the proof does not say how large it must be.

## What is proved

[`Check.lean`](Check.lean) states everything directly, almost always in plain inequalities between coordinates. This is the quarter-plane:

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
| `theorem_4_lower_bound` | In every such tiling whose squares have integer corners, a rectangle with integer corners that contains the squares 1, …, *n* has perimeter at least 2*n*^(3/2). The paper proves it for all positions. |
| `lemma_1` | Several rectangles of similar size are tiled at once by different squares that avoid a given finite set *X* of sides. |
| `lemma_2` | Several equal squares are tiled at once by different squares that include every side of a given set *F*. Only the sides outside *F* must avoid *X*. |

All names are in the namespace `OneSquareOfEachSize`. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used, with no `sorry` and no `native_decide`.

`theorem_1` is proved by the construction in Section 3 of [version 7 of the paper](https://github.com/Sinity/one-square-of-each-size/blob/9090582/paper/one-square-of-each-size.pdf), which also gives the growth bound. The shorter doubling proof in Section 1 is formalized separately, as `SquareTilings.quarter_planes_by_doubling` in [`Doubling.lean`](SquareTilings/Doubling.lean).

In `two_slit_planes` the glued surface is modelled by the complex numbers *w*, where *w* lies above the point *w*² of the plane. That this is the surface obtained by cutting and gluing two planes is explained in the paper and not proved in Lean.

## Better bounds in the paper

Version 8 of the paper proves stronger bounds than Lean has checked. They rest on a new filling lemma (Lemmas 2 and 3 of the paper), which has only a written proof.

| Theorem | Written proof, version 8 | In Lean |
|---|---|---|
| 3 | *L* ≥ *C n*^(3/2) (log 2*n*)^21 | *L* ≥ *C n*^(37/24) |
| 4 | the squares 1, …, *n* in a square of side O(*n*^(3/2) (log 2*n*)^21), largest side used O(*s* (log 2*s*)^21) | O(*n*^(37/24)) and O(*s*^(25/24)) |
| 6 | at most *N*/(log *N*)^14 sides up to *N* left out | at most *N*^0.97/2 |
| 7 | *L* ≥ *C k* (log 2*k*)^21 | *L* ≥ *C k*^(25/24) |

The exponents 3/2 and 1 in Theorem 4 cannot be lowered. We do not know whether the logarithms are needed. Theorems 6 and 7 are in [more-square-tilings](https://github.com/Sinity/more-square-tilings). `lemma_2` is Lemma 2 of version 7.

## Checking it

```sh
lake exe cache get
lake build                                 # prints the axiom report from Check.lean
lake comparator --config comparator.json   # Challenge.lean against Check.lean
```

Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module. All project files were built from a fresh clone in an empty directory, with the prebuilt Mathlib cache, and Comparator accepted the fifteen statements with the Lean kernel, con-ron and NanoDa. This was done on our own machine, so it is not an independent rebuild.

`python3 paper/figure_square.py` checks the squared square in Figure 2 of the paper and prints its drawing commands.

The new part of the proof is in [`SquareTilings/`](SquareTilings/), about 3,100 lines with the statement file. [`SquareTilings.lean`](SquareTilings.lean) has a table that says where each statement of the paper is proved. [`ConsecutiveSquares.lean`](ConsecutiveSquares.lean) is the Lean proof of our earlier paper [Consecutive squares in disjoint rectangles](https://github.com/Sinity/consecutive-squares), copied without changes. It supplies the lemma that fills one rectangle and avoids given sides.

## Earlier work

Emma Hartman's undergraduate thesis [*Tiling the half-plane with squares of integral sides*](https://web.archive.org/web/20211208030317/https://digitalrepository.wheatoncollege.edu/handle/11040/23889) (Wheaton College, Massachusetts, 2014) tiles the half-plane by different squares in two ways that do not use every integer side. It leaves open whether one square of each side can be used.

## Related projects

- [More tilings by different squares](https://github.com/Sinity/more-square-tilings), the Lean proofs of Theorems 5 to 8 of the paper: unbounded regions, prescribed multiplicities, surfaces, and the squares 1, …, *n* in a small square.
- [The small squares cannot stay together](https://github.com/Sinity/connected-squares): in no tiling of the plane by different squares are the squares 1, …, *n* connected for all *n* ≤ 25 at once; for all *n* ≤ 17 there is a tiling, with one square of each size. Both are proved in Lean, the first for squares with parallel sides.
- [Every triangle twice](https://github.com/Sinity/triangle-tilings): the plane tiled by equilateral triangles of sides 1, 2, 3, …, each side exactly twice.
- [Consecutive squares in disjoint rectangles](https://github.com/Sinity/consecutive-squares): for every large *n* the squares 1, …, *n* can be split into at least two groups, each of at least two squares that tile a rectangle.
- [Odd tiles in a perfect squared square](https://github.com/Sinity/odd-tiles): if the sides have gcd 1, at least eight tiles are odd, and at least nine if the side of the square is odd.
- [The tile gcd of perfect squared squares](https://github.com/Sinity/tile-gcd): deleting up to seven tiles never changes the gcd of the sides.

## Contributions

Sinity directed the project. Claude agents (Anthropic) found the arguments, checked them, wrote the Lean proof and the paper. The filling lemma rests on the consecutive-squares project, where OpenAI Codex and Claude agents developed the mathematics and Codex agents wrote the Lean proof, which adapts files from [Left to Solve](https://lefttosolve.com) (see [NOTICE](NOTICE)). No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
