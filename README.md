# Every triangle twice

[Paper (PDF)](paper/triangles.pdf) · [Statements: `TrianglesCheck.lean`](TrianglesCheck.lean) · [Proof](Triangles/) · [Hexagon 2612.06327](https://hexagonmath.org/2612.06327) · [Diderot](https://projectdiderot.com/papers/3043a42b-c86f-44e9-957a-118c26b5d636)

The plane can be tiled with exactly one square of each side 1, 2, 3, … For equilateral triangles this is impossible: some side must occur at least twice, by theorems of [Pach and Tardos](https://arxiv.org/abs/1805.08840) and of Richter and Wirth. Two copies are enough, and many sides need only one.

Four theorems about tilings with sides 1, 2, 3, …, verified in Lean 4 with Mathlib:

1. The plane can be tiled so that every side occurs exactly twice, once pointing up and once pointing down.
2. The plane can be tiled so that infinitely many sides occur exactly once and all others exactly twice.
3. For every *m* ≥ 1 the plane can be tiled so that the side *m* occurs exactly once and all others exactly twice.
4. The plane can be tiled so that every side occurs once or twice, and for infinitely many *N* at least *N*/69 of the sides 1, …, *N* occur once.

A fifth result (Theorem 7 of the paper) has a written proof and is not in Lean: if every side is used, and none more than M times, then infinitely many pairs of triangles share a side, so infinitely many sides are repeated.

The fourth uses a theorem about squares, which is also verified (Lemma 6 of the paper): if for infinitely many *N* at most *N*^0.97 / 2 of the numbers 1, …, *N* lie in a set *Z*, then the plane can be tiled with one square of each side outside *Z*.

`TrianglesCheck.lean` states them in plain terms: a triangle is the convex hull of its three corners in `ℂ`, the triangles cover the plane, and the interiors of any two of them are disjoint. It also prints the axioms (`propext`, `Classical.choice`, `Quot.sound`). That some side must occur at least twice is quoted from the literature and is not in Lean.

## Proof

- `Triangles/Basic.lean`: in oblique coordinates the triangles are halves of squares.
- `Triangles/Twice.lean`: shear a tiling of the plane by one square of each side and cut every square along a diagonal. The tiling by squares comes from the project `SquareTilings`.
- `Triangles/Cells.lean`: a family of triangles that contains every cell of the triangular grid exactly once tiles the plane.
- `Triangles/Grid.lean`: extend a triangle of side L to side 3L by one new triangle of side 2L, which occurs once, and a parallelogram filled with halved squares of new sides. The three rotations of this step alternate, so the triangles grow over the plane.
- `Triangles/Once.lean`: carries this tiling of the grid over to the plane.
- `Triangles/Sectors.lean`: around a triangle of side m lie three sectors of 120°. Each is a sheared quarter-plane, and the three together are tiled by one square of each side except m, cut in halves.
- `Triangles/Rhombus.lean`: a rhombus of side 65 made of 21 triangles, in which the sides 32, 33 and 65 occur once. The kernel checks its cells by computation. In a tiling by squares, the squares of sides 65c are cut like this rhombus and all others in halves.
- `Triangles/Factors.lean`: a choice of the factors c, for which many sides occur once but few squares are missing at some scales.
- `Triangles/Missing.lean`, `Triangles/Density.lean`: the squares with missing sides, and the fourth theorem.
- `MoreTilings/`: tilings by squares with prescribed multiplicities, copied from [more-square-tilings](https://github.com/Sinity/more-square-tilings); see `NOTICE`.

## Checking it

```sh
lake exe cache get
lake build                                      # prints the axiom report from TrianglesCheck.lean
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator.json        # TrianglesChallenge.lean against TrianglesCheck.lean
```

Lean and Mathlib are pinned at 4.37.1. The project [One square of each size](https://github.com/Sinity/one-square-of-each-size) supplies the tilings by squares; Lake downloads it. After Mathlib is available, the build takes about 3 minutes and 4 GB of memory on our machine. We built the project from a fresh clone there. Three further checks accepted all six theorems of `TrianglesCheck.lean`. Comparator compared the statements with `TrianglesChallenge.lean` and checked the proofs with Lean's own kernel. The independent checkers NanoDa and con-ron checked the exported proofs. Only the three standard axioms occur. All of this ran on our own machine. That file contains the same statements without proofs; its six `sorry` warnings are expected.

`python3 paper/figures.py` draws Figures 1 to 5 and checks Figures 1 and 2 and the rectangle in Figure 5 in exact arithmetic. To build the paper, run `pdflatex triangles.tex` twice in `paper/`.

## Changes

Diderot has version 6 of the paper. On Hexagon version 4 appears first and version 6 after it.

Version 6 (23 December 2026): Section 4 credits the graph of a tiling, its harmonic height and the relation between energy and area to Kenyon, whose paper we had known only from summaries. The results and proofs are the same.

Version 5 (23 December 2026): new Section 4. One triangle of each side 1, 2, 3, … and finitely many further ones never tile the plane. More generally, if every side is used and none more than M times, infinitely many sides are repeated. Written proof, not in Lean.

Version 4 (23 December 2026): the open question is corrected. One triangle of each side 2, 3, 4, … and infinitely many of side 1 tile the plane, so a single repeated side is enough if it may occur infinitely often. The question is now whether one triangle of each side 1, 2, 3, … and finitely many further ones can tile the plane.

Version 3 (23 December 2026): the open question whether only finitely many sides need to be repeated now has the condition that every side is used. Without it the spiral of triangles with the Padovan numbers as sides is an example.

Version 2 (23 December 2026): Theorems 3 and 4 and Lemma 6 are now verified in Lean; version 1 had written proofs only. Theorem 4 now has the bound *N*/69 for infinitely many *N*, where version 1 had upper density greater than 1/70.

## Related projects

- [One square of each size](https://github.com/Sinity/one-square-of-each-size): one square of each side 1, 2, 3, … tiles a quarter-plane and a half-plane.
- [More tilings by different squares](https://github.com/Sinity/more-square-tilings): unbounded regions, prescribed multiplicities, surfaces, and the squares 1, …, *n* in a small square.
- [The small squares cannot stay together](https://github.com/Sinity/connected-squares): in no tiling of the plane by different squares are the squares 1, …, *n* connected for all *n* ≤ 25 at once.
- [Consecutive squares in disjoint rectangles](https://github.com/Sinity/consecutive-squares): for every large *n* the squares 1, …, *n* can be split into at least two groups, each of at least two squares that tile a rectangle.
- [Odd tiles in a perfect squared square](https://github.com/Sinity/odd-tiles): if the sides have gcd 1, at least eight tiles are odd, and at least nine if the side of the square is odd.
- [The tile gcd of perfect squared squares](https://github.com/Sinity/tile-gcd): deleting up to seven tiles never changes the gcd of the sides.

## Contributions

Sinity directed the project. Anthropic Claude agents found the arguments, wrote the programs, the Lean proof and the paper, and checked each other's work. No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
