# Every triangle twice, version 7

> This edition is now part of [*How different can the triangles of a tiling be?*](../../triangles/). Theorems 1 to 4 below are now Theorems 1(a), 4, 1(b) and 1(c), and Theorem 7 is Theorem 2. The rest of this page is unchanged.

[Paper (PDF)](triangles-v7.pdf) · [Provenance](../../triangles/formalization.yaml) · Statements: [Theorems 1 to 4](../../../Check/Triangles.lean), [Theorem 7](../../../Check/TriangleRepeats.lean) · Proofs: [Theorems 1 to 4](../../../Triangles/), [Theorem 7](../../../Repeats/) · [Hexagon 2612.06327](https://hexagonmath.org/2612.06327) · [Diderot](https://projectdiderot.com/papers/87693460-8ee9-47bf-b90f-ff5d50885a06)

The plane can be tiled with exactly one square of each side 1, 2, 3, … For equilateral triangles this is impossible: some side must occur at least twice, by theorems of [Pach and Tardos](https://arxiv.org/abs/1805.08840) and of Richter and Wirth. Two copies are enough, and many sides need only one.

Five theorems about tilings with sides 1, 2, 3, … are verified in Lean 4 with Mathlib. Four of them construct tilings:

1. The plane can be tiled so that every side occurs exactly twice, once pointing up and once pointing down.
2. The plane can be tiled so that infinitely many sides occur exactly once and all others exactly twice.
3. For every *m* ≥ 1 the plane can be tiled so that the side *m* occurs exactly once and all others exactly twice.
4. The plane can be tiled so that every side occurs once or twice, and for infinitely many *N* at least *N*/69 of the sides 1, …, *N* occur once.

The fifth (Theorem 7 of the paper) says what no tiling can do. If every side is used, and none more than *M* times, then infinitely many pairs of triangles share a whole side, so infinitely many sides are repeated. In particular, one triangle of each side and finitely many further ones never tile the plane. More generally, if no side is used more than *M* times and only finitely many pairs share a side, then the sides that occur have density zero.

Theorem 4 uses a theorem about squares, which is also verified (Lemma 6 of the paper): if for infinitely many *N* at most *N*^0.97 / 2 of the numbers 1, …, *N* lie in a set *Z*, then the plane can be tiled with one square of each side outside *Z*.

[`Check/Triangles.lean`](../../../Check/Triangles.lean) and, for Theorem 7, [`Check/TriangleRepeats.lean`](../../../Check/TriangleRepeats.lean) state them in plain terms: a triangle is the convex hull of its three corners in `ℂ`, the triangles cover the plane, and the interiors of any two of them are disjoint. As in the paper, every triangle points up or down. Both files also print the axioms (`propext`, `Classical.choice`, `Quot.sound`). `Check/TriangleRepeats.lean` also contains Lemma 9 of the paper, stated with definitions from the proof.

Theorem 7 with *M* = 1 shows that the sides 1, 2, 3, … cannot all occur exactly once. The theorems of Pach and Tardos and of Richter and Wirth say more, since they do not need every side to occur; these are quoted and are not in Lean.

## Proof

- `Triangles/Basic.lean`: in oblique coordinates the triangles are halves of squares.
- `Triangles/Twice.lean`: shear a tiling of the plane by one square of each side and cut every square along a diagonal. The tiling by squares comes from `SquareTilings/`.
- `Triangles/Cells.lean`: a family of triangles that contains every cell of the triangular grid exactly once tiles the plane.
- `Triangles/Grid.lean`: extend a triangle of side L to side 3L by one new triangle of side 2L, which occurs once, and a parallelogram filled with halved squares of new sides. The three rotations of this step alternate, so the triangles grow over the plane.
- `Triangles/Once.lean`: carries this tiling of the grid over to the plane.
- `Triangles/Sectors.lean`: around a triangle of side m lie three sectors of 120°. Each is a sheared quarter-plane, and the three together are tiled by one square of each side except m, cut in halves.
- `Triangles/Rhombus.lean`: a rhombus of side 65 made of 21 triangles, in which the sides 32, 33 and 65 occur once. The kernel checks its cells by computation. In a tiling by squares, the squares of sides 65c are cut like this rhombus and all others in halves.
- `Triangles/Factors.lean`: a choice of the factors c, for which many sides occur once but few squares are missing at some scales.
- `Triangles/Missing.lean`, `Triangles/Density.lean`: the squares with missing sides, and the fourth theorem.
- `MoreTilings/`: tilings by squares with prescribed multiplicities, from [More tilings by different squares](../more-tilings/).
- `Repeats/`: Theorem 7. If only finitely many pairs share a side, then almost all segments have one triangle on one side and two on the other (`Descent.lean`, `Segments.lean`). So far out the triangles are arranged like a triangular lattice on a cylinder or contain a half-plane of it (`Orbits.lean`). On a cylinder the sides satisfy a linear recurrence and have density zero (`Cylinder.lean`, `Sparse.lean`). The bound *M* excludes the half-plane (`NoHalf.lean`): there the sides would be given by polynomials. For degree at most 2 too many triangles have small sides, and for higher degree the triangles would overlap. The paper excludes the higher degrees by comparing areas (Lemma 14), and Lean by a barrier of low triangles. Lean does not need Lemma 10.

## Checking it

In the main folder of the repository:

```sh
lake exe cache get
lake build Check.Triangles Check.TriangleRepeats   # prints the axiom reports
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config papers/triangles/comparator.json
lake comparator --config papers/triangles/comparator-repeats.json   # Theorem 7
```

Lean and Mathlib are pinned at 4.37.1. The Lean files of [One square of each size](../../one-square-of-each-size/) supply the tilings by squares. Comparator accepted the six theorems of `Check/Triangles.lean` here with Lean's kernel and NanoDa (8 minutes, 4.1 GiB). In the repository this paper had before, the build after Mathlib took about 3 minutes and 4 GB of memory on our machine. We built it from a fresh clone there, and three further checks accepted the six theorems of `Check/Triangles.lean`. Comparator compared the statements with [`Challenge/Triangles.lean`](../../../Challenge/Triangles.lean) and checked the proofs with Lean's own kernel. The independent checkers NanoDa and con-ron checked the exported proofs. Only the three standard axioms occur. All of this ran on our own machine. That file contains the same statements without proofs; its six `sorry` warnings are expected.

Theorem 7 was added in this repository. [`Challenge/TriangleRepeats.lean`](../../../Challenge/TriangleRepeats.lean) has its three statements without proofs, with three expected `sorry` warnings. On 24 December 2026 we built it with Lean on our own machine; its theorems use only the three standard axioms. Comparator found the statements identical to those in this file, and accepted the proof with Lean's own kernel and with the independent checker NanoDa, in four minutes with at most 4.6 GiB.

`python3 figures.py` draws Figures 1 to 5 and checks Figures 1 and 2 and the rectangle in Figure 5 in exact arithmetic. To build the paper, run `pdflatex triangles-v7.tex` twice in this folder.

## Changes

Version 7 (24 December 2026): Theorem 7 and Lemma 9 are now verified in Lean. The written proof of Theorem 7 is shorter. Its new Lemma 14 also says which cones are possible without the bound *M*; this has a written proof and is not in Lean.

Version 6 (23 December 2026): Section 4 credits the graph of a tiling, its harmonic height and the relation between energy and area to Kenyon, whose paper we had known only from summaries. The results and proofs are the same.

Version 5 (23 December 2026): new Section 4. One triangle of each side 1, 2, 3, … and finitely many further ones never tile the plane. More generally, if every side is used and none more than M times, infinitely many sides are repeated. Written proof, not in Lean.

Version 4 (23 December 2026): the open question is corrected. One triangle of each side 2, 3, 4, … and infinitely many of side 1 tile the plane, so a single repeated side is enough if it may occur infinitely often. The question is now whether one triangle of each side 1, 2, 3, … and finitely many further ones can tile the plane.

Version 3 (23 December 2026): the open question whether only finitely many sides need to be repeated now has the condition that every side is used. Without it the spiral of triangles with the Padovan numbers as sides is an example.

Version 2 (23 December 2026): Theorems 3 and 4 and Lemma 6 are now verified in Lean; version 1 had written proofs only. Theorem 4 now has the bound *N*/69 for infinitely many *N*, where version 1 had upper density greater than 1/70.

## Contributions

Sinity directed the project. Anthropic Claude agents found the arguments, wrote the programs, the Lean proof and the paper, and checked each other's work. No human mathematical review is claimed.

Licence: [Apache-2.0](../../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../../NOTICE)).
