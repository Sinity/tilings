# How many tiles in a perfect rectangle can escape a common prime?

*Working note, kept with the repository for context. Scripts named here are in `probes/`. Only the statements listed in the README as Lean-verified are kernel-checked.*

Let a nonsingleton rectangle be tiled by distinct integer squares, with tile gcd one. Let k(p) count sides not divisible by the prime p. The following bounds hold over all such rectangles, with no restriction on the shape of the outer rectangle.

| p | Minimum k(p) | Witness width × height | Order |
|---:|:---:|:---:|---:|
| 2 | 3 | 259 × 261 | 13 |
| 3 | 5 | 781 × 680 | 15 |
| 5 | 6 | 54,117 × 82,078 | 25 |
| 7 | 7 | 33 × 32 | 9 |
| 11 | 8 | 69 × 61 | 9 |
| ≥13 | at least 8 | | |

This gives sharp universal thresholds at the first five primes. Witness orders in the table need not be minimal. For nonprimitive inventories divide all lengths by their gcd first. These are necessary conditions on each part of a consecutive-prefix partition, including any part containing a prime greater than half the prefix bound, which is automatically primitive. They do not settle the partition problem.

## Lower bounds

The proof for p=2 in three-odd.md is analytic. For the odd primes the proof is computer-assisted. The mixed-incidence determinant bound from seven.md applies to any proper selection of k exceptional columns. It gives p≤binom(k,⌊k/2⌋). Since a nonsingleton perfect rectangle has at least nine tiles, a selection of k≤7 is proper. Thus for odd primes we need only k=3,…,7 and p≤35. Both board sides divisible by p is already excluded by the r=0 case of seven.py. The remaining cases are checked by rect.py, using the same routines for finite-field elimination, interval compatibility and real geometry as seven.py.

Normalize all residues by one nonzero dimension and orient so the width and height residues are (q,1). If q is nonzero we can also exchange axes and renormalize, so only one of q and its inverse is needed.

* For the x-axis the projected exceptional intervals have endpoint extremes of residues 0 and q, with active-section sums 1. For the y-axis the extremes are 0 and 1, with active-section sums q. These facts follow from the same sections as in seven.md. The degree bound on the extreme ranks is one when the transverse sum is nonzero and two otherwise. The enumeration allows full-span intervals since a square tile could extend across the short dimension.
* Routine signatures first solves the linear equations with normalized transverse sum 1 and the final endpoint free. It also solves for sum 0 with final endpoint fixed at 1. This covers both coordinate directions. To obtain the y-axis record when q≠0, look up endpoint residue 1/q and transverse sum 1, then rescale all its residues by q. When q=0, look up endpoint residue 1 and transverse sum 0 directly.
* Match permutations, interval disjointness and zero-residue gaps as before. The linear equality between the two *board* spans is omitted. The k equalities between paired projections of individual squares remain, along with positivity of the gaps and distinctness of all tile sizes.

All positive survivor counts follow. A survivor satisfies necessary conditions only. An empty count excludes that case.

| k | p | q and corresponding count |
|---:|---:|:---|
| 5 | 3 | 2 → 18 |
| 6 | 3 | 0 → 63 |
| 6 | 5 | 4 → 20 |
| 7 | 3 | 1 → 918 |
| 7 | 5 | 0 → 55, 4 → 42 |
| 7 | 7 | 2 → 5, 3 → 8 |

To reproduce, run seven.py and rect.py from the same directory, each with Python 3 and no arguments.

## Witnesses

The p=2 witness is [Bouwkamp's order-13 rectangle](https://dwc.knaw.nl/DL/publications/PU00018294.pdf#page=2), checked in three_odd.py. The other constructions use the following [catalogued perfect rectangles](https://www.squaring.net/sq/sr/spsr/spsr.html), encoded by listing the side of the tile occupying the lowest then leftmost unfilled point at each step.

* M has dimensions 33 × 32 and code (18,15,7,8,14,4,10,1,9).
* B has dimensions 69 × 61 and code (36,33,5,28,25,9,2,7,16).
* C has dimensions 57 × 55 and code (30,27,3,11,13,25,8,17,2,15).

M and B directly witness p=7 and 11, respectively. The other two examples come from solving the geometry of surviving projections and filling two rectangular gaps in each. Triples give x, y and side, with y increasing upwards.

For p=3 use the five squares

    (0,0,389)  (291,389,98)  (389,392,95)  (389,0,392)  (291,487,193).

Fill the two gaps with a 291-square at (0,389) and M scaled ninefold at (484,392).

For p=5 use the six squares

    (27239,27397,158)  (27239,54433,203)  (27239,27555,26878)
    (0,27397,27239)    (0,0,27397)        (0,54636,27442).

Fill the gaps with transposed M scaled by 835 at (27397,0) and transposed C scaled by 485 at (27442,54433). Each replacement scale is a multiple of the relevant prime.

The standalone rect_check.py verifies all four odd-prime examples by checking containment, pairwise interior disjointness, total area, gcd, distinctness and residue counts. No Lean verification or priority claim is made.
