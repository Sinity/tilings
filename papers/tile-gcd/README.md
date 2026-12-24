# Odd tiles and the gcd of a perfect squared square

[Paper, version 7 (PDF)](paper/tile-gcd.pdf) · Statements: [1](Challenge.lean), [2](lean-tile-primes/TilePrimesChallenge.lean) · Lean proofs: [`TileGcd`](TileGcd/), [`lean-tile-primes`](lean-tile-primes/) · Provenance: [1](formalization.yaml), [2](lean-tile-primes/formalization.yaml) · [Computations](probes/)

Dissect a square into at least two squares of distinct integer sides, and let *g* be the gcd of the sides. **Deleting any seven tiles never changes *g*.** Eight deletions can double it, so seven is best possible; they can do nothing worse.

![The side-110 perfect squared square with its eight odd tiles in green, and the side-316 square with its ten tiles not divisible by three in green](paper/witnesses.svg)

The numbers are side lengths. Left: Duijvestijn's square 110A of side 110 has gcd 1 and exactly eight odd sides; deleting them leaves gcd 2. Right: the square of side 316 has gcd 1 and exactly ten sides not divisible by 3; deleting them leaves gcd 3.

The reason is a bound for each prime. In a *primitive* perfect squared square (sides with gcd 1), at least eight sides are odd, and at least nine if the side of the board is odd. For the prime 3, at least nine sides are not divisible by 3 if 3 divides the side of the board, and at least ten otherwise. These four bounds are sharp. For every prime from 5 on, at least **ten** sides are not divisible by it, and at least ten are not divisible by 4. So nine deletions never multiply the gcd by 4.

Published at [Hexagon 2612.05700](https://hexagonmath.org/2612.05700) · [Diderot](https://projectdiderot.com/papers/440fd749-a427-4932-bca9-ed2a23ce13b7) · [Palomar registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000020&version=2). New in version 7:

- At least ten sides are not divisible by 4; version 6 had nine.
- If a prime divides a side of the board or of a tile, but not all sides, then it is at most C(*k*, ⌊*k*/2⌋), where *k* is the number of tiles whose side it does not divide. This now holds for every rectangle. The same holds for composite moduli, up to the gcd, and it bounds what deletions can do.
- For the least number of sides not divisible by *m*, squares with side divisible by *m* and rectangles with both sides divisible by *m* give the same answer. For *m* = 4 it is ten, eleven or twelve.
- A computation, not in Lean, gives at least twelve for every prime from 5 on.

The paper contains the earlier paper *Odd tiles in a perfect squared square* ([Hexagon 2612.05367](https://hexagonmath.org/2612.05367)). The registry entry has the 41 statements of version 5.

## What is proved in Lean

The statements are in two files, both in the namespace `TileGcd`: [`Challenge.lean`](Challenge.lean) has the 49 theorems of version 6, proved in [`TileGcd`](TileGcd/) and [`TileGcdTen`](TileGcdTen/); [`TilePrimesChallenge.lean`](lean-tile-primes/TilePrimesChallenge.lean) has the 14 new ones, proved in [`lean-tile-primes`](lean-tile-primes/), a Lean project of its own that uses this one. `nonmult m S` is the set of sides not divisible by `m`.

New in version 7:

| Lean name | Statement |
|---|---|
| `ten_nonmult_four_square` | Primitive squares: at least 10 nonmultiples of 4. |
| `delete_nine_not_four` | Squares: deleting ≤ 9 tiles never multiplies the gcd by a multiple of 4. |
| `Repeated.modulus_bound_rect` | Rectangles, equal tiles allowed: if *m* divides a side of the rectangle or of a tile, and *k* sides are not divisible by *m*, then *m* divides *D* · gcd for some 0 < *D* ≤ C(*k*, ⌊*k*/2⌋). |
| `Repeated.prime_le_rect`, `Repeated.delete_factor_le_rect` | So a prime that does not divide all sides is at most C(*k*, ⌊*k*/2⌋) < 2^*k*, and deleting *d* tiles, but not all, multiplies the gcd by at most C(*d*, ⌊*d*/2⌋). |
| `Packed.rigid` | If the lines of a tiling move so that every tile stays a square, the motion is a change of scale. |
| `least_nonmult`, `squareCounts_eq`, `exists_square` | Squares and rectangles whose sides are divisible by *m* have the same possible numbers of nonmultiples of *m*. |
| `least_nonmult_four` | For *m* = 4 the least number is ten, eleven or twelve. |
| `Witness.twelve_four_rect`, `Witness.twelve_four_square` | A 1040 × 1048 rectangle with exactly 12 nonmultiples of 4, and the existence of such a square. |
| `Witness.nine_odd_order` | The square of side 139 with exactly nine odd sides has 23 tiles. |
| `corner_law` | The balance of tile corners modulo *m* on both axes, used for the bound ten for 4. |

From version 6:

| Lean name | Statement |
|---|---|
| `delete_seven` | **Squares: deleting ≤ 7 tiles never changes the gcd.** |
| `nine_nonmult_odd`, `eight_nonmult_two`, `eight_nonmult_modulus` | Primitive squares: at least 9 nonmultiples of every odd prime, 8 odd sides, 8 nonmultiples of every modulus *m* ≥ 2. |
| `delete_eight_double` | **Squares: deleting ≤ 8 tiles leaves the gcd unchanged or doubles it.** |
| `nine_nonmult_four`, `ten_nonmult_four` | At least 9 nonmultiples of 4 in primitive squares, and at least 10 in primitive rectangles with both sides divisible by 4. |
| `delete_eight`, `delete_eight_two_pow` | Two steps towards this: ≤ 8 deletions bring in no odd prime, and by counting spanning trees at most the factor 64. The proof of `delete_eight_double` uses the first. |
| `eight_nine` | Primitive squares: at least 8 odd sides, and at least 9 if the side of the board is odd. |
| `ten_nonmult`, `ten_nonmult_rect` | At least 10 nonmultiples of every prime *p* ≥ 5: in primitive squares, and in primitive rectangles with both sides divisible by *p*. |
| `nine_ten` | Primitive squares of side *n*: at least 9 nonmultiples of 3 if 3 ∣ *n*, at least 10 otherwise. |
| `nine_nonmult_of_dvd`, `nine_nonmult_of_not_dvd` | The two cases of the bound nine. The first holds for primitive rectangles with both sides divisible by the odd prime; the second needs no primitivity. |
| `potential`, `level_law`, `class_law` | The balance of signed sides along one axis, on which the proof rests. |
| `exists_rect` | For a dissection of a rectangle with real sides, one factor turns the sides of the rectangle and of all tiles into integers, and the tiles of these sides have a dissection with integer corners. |
| `scale`, `transfer` | Every dissection is *g* times a primitive one; deletions transfer to the quotient. |
| `three_nonmult`, `delete_two` | Rectangles: at least 3 nonmultiples of every modulus (primitive), and deleting ≤ 2 tiles never changes the gcd. |
| `eight_nonmult_of_dvd` | Primitive rectangles with both sides divisible by *m* ≥ 2: at least 8 nonmultiples of *m*. |
| `six_nonmult_rect`, `five_nonmult_of_three`, `card_mod_three` | Primitive rectangles: at least 6 nonmultiples if *p* ≥ 5 is prime and *W* ≡ *H* mod *p*; at least 5 nonmultiples of 3. For any rectangle, the number of sides not divisible by 3 is congruent to *WH* modulo 3. |
| `Repeated.prime_lt_two_pow`, `Repeated.delete_factor_le` | Squares, equal tiles allowed: if a prime *p* divides the side of the board or of some tile but not all tiles, and *k* sides are not divisible by *p*, then *p* < 2^*k*. Deleting *d* tiles, but not all, multiplies the gcd by at most the binomial coefficient of *d* over ⌊*d*/2⌋. |
| `Repeated.modulus_bound`, `Repeated.prime_le`, `Repeated.prime_lt_sq`, `Repeated.prime_lt_four_pow` | The corresponding bounds for rectangles. |
| `Witness.*` | Explicit dissections: squares of side 110, 1026 and 316 where 8, 9 and 10 deletions change the gcd; a square of side 139 with exactly nine odd sides; Bouwkamp's 259 × 261 rectangle, where 3 do; a 195 × 141 rectangle attaining nine for the prime 3; and rectangles with 5, 6, 7, 8 nonmultiples of 3, 5, 7, 11. |

Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used, with no `native_decide`. The other theorems use integer sides and corners; `exists_rect` shows that this is no restriction for tiles of different sizes. Six catalogue squares in Section 9 of the paper are checked in [`TileGcd/Catalogue.lean`](TileGcd/Catalogue.lean).

## The idea

Look at one axis. The heights at which tiles begin or end are the vertices of a graph, and each tile not divisible by *p* is an edge from its lower to its upper height. If *p* does not divide the side of the board, the board is one more edge, counted negatively. At every height the signed sides balance modulo *p*. Over all heights in one residue class they balance exactly, because a multiple of *p* starts and ends in the same class. All edges have different lengths. A finite search, evaluated by the Lean kernel and proved sound for all odd primes at once, shows that no such graph has eight or fewer tiles. For primes from 5 on a longer search excludes nine tiles too. Section 6 of the paper does the case of four edges by hand.

For 4 the proof needs no search: it counts tile corners on both axes. For large moduli, let the lines of the tiling move by amounts that depend only on their positions modulo *m*. Only a change of scale can do this, so a system of linear equations, one for each tile not divisible by *m*, has a small determinant that *m* divides, up to the gcd.

## Checking it

```sh
lake exe cache get
lake build TileGcd.Zero && lake build TileGcd.One   # two long kernel computations, one at a time
lake build                                          # everything of version 6, with the axiom report
export PATH="$(lean --print-prefix)/bin:$PATH"          # Comparator needs nanoda_bin from the toolchain
lake comparator --config comparator.json            # Challenge.lean against the proofs

cd lean-tile-primes                                 # the theorems new in version 7
lake exe cache get
lake build
lake comparator --config comparator.json
```

Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module. Comparator accepted the 41 statements of version 5 locally, with the Lean kernel and NanoDa; it has not been run on the eight that are new in version 6. It accepted the 14 new statements of version 7, with both kernels. A third kernel, con-ron, ran out of memory at 12 GiB here on version 4 and decided nothing. The two long computations take about 4 and 9 minutes and stay below 4 GiB. The search for ten in `TileGcdTen/` is cut into many short runs, in files that are built one after another, which takes about 75 minutes and at most 6 GB here; [`scripts/plan.sh`](scripts/plan.sh) writes these files again.

## What is not proved

- The exact minimum for primes *p* ≥ 5. Lean proves ten. The programs in [`probes/eleven-tiles`](probes/eleven-tiles/) give at least twelve; each of the two long searches was run once. The catalogues give upper bounds from 13 up (`probes/catalogue.py`).
- Whether some primitive square has exactly ten sides not divisible by 4. The catalogues have one with eleven.
- The exact minima for rectangles beyond *p* = 2 and 3. `probes/rect.py` indicates 6, 7, 8 for *p* = 5, 7, 11.

These scripts are exact computations but not formal proofs, and no theorem depends on them. `probes/levels.py` is a separate Python version of the search in the proof. The files in `notes/` are older working notes.

## Related projects

- [One square of each size](https://github.com/Sinity/one-square-of-each-size): one square of each side 1, 2, 3, … tiles a quarter-plane and a half-plane.
- [More tilings by different squares](https://github.com/Sinity/more-square-tilings): unbounded regions, prescribed multiplicities, surfaces, and the squares 1, …, *n* in a small square.
- [The small squares cannot stay together](https://github.com/Sinity/connected-squares): in no tiling of the plane by different squares are the squares 1, …, *n* connected for all *n* ≤ 19 at once; for all *n* ≤ 18 there is one.
- [Every triangle twice](https://github.com/Sinity/triangle-tilings): the plane tiled by equilateral triangles of sides 1, 2, 3, …, each side exactly twice.
- [Consecutive squares in disjoint rectangles](https://github.com/Sinity/consecutive-squares): for every large *n* the squares 1, …, *n* can be split into at least two groups, each of at least two squares that tile a rectangle.
- [Odd tiles in a perfect squared square](https://github.com/Sinity/odd-tiles): the first Lean proof that at least eight tiles are odd, and at least nine if the side of the square is odd. The paper is now part of the paper here.

## Sources and contributions

- Dissections from C. J. Bouwkamp (1947), A. J. W. Duijvestijn and S. E. Anderson's catalogues at [squaring.net](https://www.squaring.net); the network theory of Brooks, Smith, Stone and Tutte (1940); parity observations by Anderson and J. DeVincentis.
- The eight-and-nine odd tile bound is from the earlier paper [Odd tiles in a perfect squared square](https://hexagonmath.org/2612.05367) ([Sinity/odd-tiles](https://github.com/Sinity/odd-tiles)).
- The method for large moduli is close to that of P. Perrier ([arXiv:2605.01944](https://arxiv.org/abs/2605.01944)); earlier bounds of this kind are due to Conway and Kenyon. Theorem 7.4 uses the filling lemma of [One square of each size](https://github.com/Sinity/one-square-of-each-size).
- Sinity directed the project. OpenAI Codex (GPT-6.3 Astra) and Anthropic Claude (Fable 5.2, Opus 5.5, Opus 5.6) developed the mathematics, the Lean proofs, the computations and the text. No human mathematical review is claimed, and no claim of priority is made beyond the literature search described in the paper.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
