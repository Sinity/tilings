# The small squares cannot stay together

[Paper (PDF)](paper/connected-squares.pdf) · [Statements with proofs: `Check.lean`](Check.lean) · [Statements only: `Challenge.lean`](Challenge.lean) · [Provenance](formalization.yaml) · [Hexagon 2612.06334](https://hexagonmath.org/2612.06334) · [Diderot](https://projectdiderot.com/papers/7cafa892-eeb1-494e-ad55-930281f16cb8)

The paper here is version 4. Version 3 had the exact value 18 first, and versions 1 and 2 the bounds 17 and 24. New in version 4: Lean also proves that the sides of the squares are parallel.

The plane can be tiled with exactly one square of each side 1, 2, 3, … Frederick and James Henle proved this in 2008. In [2015](https://www.squaring.net/sq/stp/113.pdf#page=16) they asked whether such a tiling can keep its small squares together, so that for every *n* the squares 1, …, *n* form a connected set. It cannot. One can get as far as 18.

**Theorem 1.** If the squares of sides 1, …, 19 occur in a tiling of the plane by squares with
different integer side lengths, in any position, then for some n ≤ 19 the squares 1, …, n are not
connected, even if touching at a corner counts.

**Theorem 2.** There is a tiling of the plane with exactly one square of each side 1, 2, 3, … in which, for every
*n* ≤ 18, the squares 1, …, *n* are connected along segments of positive length.

So the largest *n* for which 1, …, *k* can be connected for all *k* ≤ *n* in one tiling is 18.

Lean has checked both theorems as they stand here.

## What Lean checks

`Check.lean` states the theorems in plain terms, with Mathlib definitions only, and prints the axioms (`propext`, `Classical.choice`, `Quot.sound`). In the namespace `TiltedPrefixes` every square may be turned by any angle; in `ConnectedPrefixes` the sides are parallel to the axes.

| Lean name | Statement |
|---|---|
| `TiltedPrefixes.parallel_sides` | In a tiling of the plane by squares with different positive integer sides, any two angles differ by a multiple of 90°. |
| `TiltedPrefixes.not_connected` | Theorem 1. The squares have different positive integer sides, arbitrary real positions and arbitrary angles, and they tile the whole plane. The sides 1, …, 19 occur; larger sides may be missing. Two squares are in contact if they have a common point. |
| `TiltedPrefixes.not_connected_by_segments` | The same if contact means a common segment of positive length. |
| `TiltedPrefixes.union_not_connected` | The same for the union of the squares 1, …, *n* as a subset of the plane. |
| `ConnectedPrefixes.not_connected`, `not_connected_by_segments`, `union_not_connected` | The last three for squares with sides parallel to the axes, as in version 3. |
| `ConnectedPrefixes.eighteen_connected` | Theorem 2. All corners of the tiling have integer coordinates. |

## The Lean proof

It follows the paper, with the differences listed in Section 5 there.

Parallel sides, in `ParallelSides/`: two squares that share a point which is a corner of neither have opposite sides there, so they are parallel. There are countably many corners, and the plane without a countable set is connected.

Theorem 1 for parallel sides, in `ConnectedSquares/`:

1. `Reduction.lean`: rounding down all coordinates keeps the tiling and all contacts, so integer
   positions are enough. By symmetry the square 2 has two positions relative to the square 1.
2. `Checker.lean`: the function `run` checks a refutation of a partial placement. It follows
   free corners and the edges between them, keeps a lower bound for the side of the tile at
   each corner, and tries every position of the next square.
3. `Sound.lean`: every rule of `run` is a lemma about tilings.
4. `Data/`, `Pieces.lean`: 25 certificates, checked by evaluation in the kernel.

Theorem 2:

1. `ConnectedSquares/Example.lean`: 94 different squares, among them 1, …, 18, fill a rectangle except for three pieces at its corners, and each of the squares 2, …, 18 shares a segment with a smaller one.
2. `ConnectedPlane/Sequences.lean`: the sides of the squares in all rounds belong to four sequences of Fibonacci type. Remainders modulo 3571 and the growth of the sequences show that they are all different.
3. `ConnectedPlane/Rounds.lean`: rounds of eight larger squares keep the shape and make the missing pieces large. Then the filling lemma of [One square of each size](https://github.com/Sinity/one-square-of-each-size) fills them, cut into six rectangles, with new different squares.
4. `ConnectedPlane/Plane.lean`: four large rectangles go round this rectangle like a pinwheel. They are filled in the same way, with the smallest unused square among the new ones. Infinitely many steps fill the plane. `ConnectedPlane/Start.lean` puts the parts together.

The filling lemma is in `SquareTilings/` and `ConsecutiveSquares.lean`, copied without changes from that project (see [NOTICE](NOTICE)).

## Checking it

```sh
lake exe cache get
lake build                                 # prints the axiom report from Check.lean
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator.json   # Challenge.lean against Check.lean
```

Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module. On our own machine all files of this project were compiled anew, with Mathlib already built. That took about 7 minutes and at most 3.3 GB of memory. Comparator compared the eight statements in `Challenge.lean` with `Check.lean` and accepted the proofs with Lean's own kernel (8 minutes, 4.6 GB). That run left out NanoDa, which `comparator.json` switches on; NanoDa and con-ron have not been run on this version.

The certificates are included. They can be generated again:

```sh
g++ -std=c++20 -O2 -o certificates scripts/certificates.cc
./certificates 19 5000 pieces.txt
python3 scripts/write_pieces.py 19 pieces.txt ConnectedSquares 10
```

## The programs of the paper

They check the theorems without Lean and are in `scripts/`. The first lines of each file say how to run it.

- `weak.cc`: the search of Section 2, which proves Theorem 1. It takes a few seconds.
- `weak2.cc`: the same two rules, programmed in another way, with the same numbers. It takes about a minute.
- `pa.cc`, `pb.cc`: the second search, with the stronger rules of Section 3.
- `check18.py`: checks the 94 squares in `start94.txt` and the inequalities for Theorem 2, and draws Figures 1 and 3.

To build the paper, run `pdflatex connected-squares.tex` twice in `paper/`.

## Related projects

- [One square of each size](https://github.com/Sinity/one-square-of-each-size): one square of each side 1, 2, 3, … tiles a quarter-plane and a half-plane.
- [More tilings by different squares](https://github.com/Sinity/more-square-tilings): unbounded regions, prescribed multiplicities, surfaces, and the squares 1, …, *n* in a small square.
- [Every triangle twice](https://github.com/Sinity/triangle-tilings): the plane tiled by equilateral triangles of sides 1, 2, 3, …, each side exactly twice.
- [Consecutive squares in disjoint rectangles](https://github.com/Sinity/consecutive-squares): for every large *n* the squares 1, …, *n* can be split into at least two groups, each of at least two squares that tile a rectangle.
- [Odd tiles in a perfect squared square](https://github.com/Sinity/odd-tiles): if the sides have gcd 1, at least eight tiles are odd, and at least nine if the side of the square is odd.
- [The tile gcd of perfect squared squares](https://github.com/Sinity/tile-gcd): how deleting a few tiles can change the gcd of the sides.

## Contributions

Sinity directed the project. Anthropic Claude agents found the arguments, wrote the programs, the Lean proof and the paper, and checked each other's work. The filling lemma rests on the project [Consecutive squares in disjoint rectangles](https://github.com/Sinity/consecutive-squares), where OpenAI Codex and Claude agents developed the mathematics and Codex agents wrote the Lean proof, which adapts files from [Left to Solve](https://lefttosolve.com). No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
