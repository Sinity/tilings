# Every triangle twice

[Paper (PDF)](paper/triangles.pdf) · [Statements: `Check.lean`](Check.lean) · [Proof](Triangles/) · [Hexagon 2612.06327](https://hexagonmath.org/2612.06327) · [Diderot](https://projectdiderot.com/papers/be95fbc2-4e22-43cc-99d6-2600e807887e)

The plane can be tiled with exactly one square of each side 1, 2, 3, … For equilateral triangles this is impossible: some side must occur at least twice, by theorems of [Pach and Tardos](https://arxiv.org/abs/1805.08840) and of Richter and Wirth. Two copies are enough.

Two theorems about tilings with sides 1, 2, 3, …, verified in Lean 4 with Mathlib:

1. The plane can be tiled so that every side occurs exactly twice, once pointing up and once
   pointing down.
2. The plane can be tiled so that infinitely many sides occur exactly once and all others exactly
   twice.

`Check.lean` states both in plain terms: a triangle is the convex hull of its three corners in `ℂ`,
the triangles cover the plane, and the interiors of any two of them are disjoint. It also prints the
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proof

- `Triangles/Basic.lean`: in oblique coordinates the triangles are halves of squares.
- `Triangles/Twice.lean`: shear a tiling of the plane by one square of each side and cut every square
  along a diagonal. The tiling by squares comes from the project `SquareTilings`.
- `Triangles/Grid.lean`: extend a triangle of side L to side 3L by one new triangle of side 2L, which
  occurs once, and a parallelogram filled with halved squares of new sides. The three
  rotations of this step alternate, so the triangles grow over the plane.
- `Triangles/Once.lean`: carries this tiling of the grid over to the plane.

Theorems 3 and 4 of the paper have written proofs and are not in Lean: any one chosen side can be made to occur once and all others twice, and the sides that occur once can have upper density greater than 1/70.

## Checking it

```sh
lake exe cache get
lake build          # prints the axiom report from Check.lean
```

Lean and Mathlib are pinned at 4.37.1. The project [One square of each size](https://github.com/Sinity/one-square-of-each-size) supplies the tilings by squares; Lake downloads it. The build takes about 7 minutes and 2.5 GB of memory after Mathlib is available. We built the project from a fresh clone on our own machine. Comparator and independent proof checkers other than Lean's own kernel have not been run yet.

`python3 paper/figures.py` draws the figures and checks Figures 1 and 2 and the rectangle in Figure 5 in exact arithmetic. To build the paper, run `pdflatex triangles.tex` twice in `paper/`.

## Related projects

- [One square of each size](https://github.com/Sinity/one-square-of-each-size): one square of each side 1, 2, 3, … tiles a quarter-plane and a half-plane.
- [More tilings by different squares](https://github.com/Sinity/more-square-tilings): unbounded regions, prescribed multiplicities, surfaces, and the squares 1, …, *n* in a small square.
- [The small squares cannot stay together](https://github.com/Sinity/connected-squares): in a tiling of the plane by different squares, the squares 1, …, *n* cannot be connected for every *n* ≤ 25.

## Contributions

Sinity directed the project. Anthropic Claude agents found the arguments, wrote the programs, the Lean proof and the paper, and checked each other's work. No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
