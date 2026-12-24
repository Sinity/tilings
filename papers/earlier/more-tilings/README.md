# More tilings by different squares

[Paper (PDF)](paper/more-tilings.pdf) · [Statements: `Check.lean`](Check.lean) · [Proof](MoreTilings.lean) · [Hexagon 2612.06348](https://hexagonmath.org/2612.06348) · [Diderot](https://projectdiderot.com/papers/0bcc324f-5978-43e7-9d20-3e0d552fe175)

**The paper is now part of [One square of each size, and other tilings by different squares](https://github.com/Sinity/one-square-of-each-size/blob/main/paper/one-square-of-each-size.pdf)** ([Hexagon 2612.06070](https://hexagonmath.org/2612.06070)). Theorems 1 to 4 below are Theorems 5 to 8 there. The Lean proofs stay in this repository.

The plane, the half-plane and the quarter-plane can be tiled with exactly one square of each side 1, 2, 3, … This project answers four further questions about tilings by squares with different integer sides. All four theorems of the paper are verified in Lean 4 with Mathlib, with squares at integer positions. Only in Theorem 1 does the paper claim more: there an enlarged region with an end that is a half-strip cannot be tiled by different squares at any positions. The paper explains why integer positions are enough for this; that step is not in Lean.

| Paper | Statement | Lean name |
|---|---|---|
| Theorem 1 | An unbounded region bounded by finitely many horizontal and vertical edges with integer end points, scaled by any large integer, can be tiled with one square of each side 1, 2, 3, … if and only if no end of the region is a half-strip. | `theorem_D` |
| Theorem 2 | Quarter-planes, and the plane, can be tiled so that the side *n* occurs exactly *f*(*n*) times, for every *f* with values 0, 1, 2, …, ∞ that has few zeros. | `theorem_M_quarter_planes`, `theorem_M_finitely_many`, `theorem_M_plane` |
| Theorem 3 | Every closed surface glued from *k* squares of side *L* ≥ *C* *k*<sup>25/24</sup> can be tiled by different squares so that no line across a face and no glued edge consists of sides of tiles. | `theorem_S` |
| Theorem 4 | For ε > 0 and all large *n*, every square of side *L* ≥ (1 + ε) *n*<sup>3/2</sup>/√3 can be tiled by different squares, among them the squares of sides 1, …, *n*. If *L* ≤ *n*<sup>1.51</sup>, at most 4000 *n*<sup>0.95</sup> other squares are needed. | `theorem_E` |

[`Check.lean`](Check.lean) states them in inequalities between coordinates and prints the axioms (`propext`, `Classical.choice`, `Quot.sound`). The definitions for surfaces are in [`MoreTilings/SurfaceStatement.lean`](MoreTilings/SurfaceStatement.lean), a short file without proofs. [`MoreTilings.lean`](MoreTilings.lean) lists where each part is proved.

## Checking it

```sh
lake exe cache get
lake build          # prints the axiom report from Check.lean
```

Lean and Mathlib are pinned at 4.37.1. The project [One square of each size](https://github.com/Sinity/one-square-of-each-size) supplies the filling lemma; Lake downloads it. The build, including that project, takes about 3 minutes and 2.2 GB of memory after Mathlib is available. We built the project from a fresh clone on our own machine. Comparator and independent proof checkers other than Lean's own kernel have not been run yet.

`python3 -I paper/figures.py` checks the grid block on the left of Figure 3 in exact arithmetic and draws the figure. To build the paper, run `pdflatex more-tilings.tex` twice in `paper/`.

## Related projects

- [One square of each size](https://github.com/Sinity/one-square-of-each-size): one square of each side 1, 2, 3, … tiles a quarter-plane and a half-plane.
- [The small squares cannot stay together](https://github.com/Sinity/connected-squares): in no tiling of the plane by different squares are the squares 1, …, *n* connected for all *n* ≤ 25 at once.
- [Every triangle twice](https://github.com/Sinity/triangle-tilings): the plane tiled by equilateral triangles of sides 1, 2, 3, …, each side exactly twice.
- [Consecutive squares in disjoint rectangles](https://github.com/Sinity/consecutive-squares): for every large *n* the squares 1, …, *n* can be split into at least two groups, each of at least two squares that tile a rectangle.
- [Odd tiles in a perfect squared square](https://github.com/Sinity/odd-tiles): if the sides have gcd 1, at least eight tiles are odd, and at least nine if the side of the square is odd.
- [The tile gcd of perfect squared squares](https://github.com/Sinity/tile-gcd): deleting up to seven tiles never changes the gcd of the sides.

## Contributions

Sinity directed the project. Anthropic Claude agents found the arguments, wrote the programs, the Lean proof and the paper, and checked each other's work. No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
