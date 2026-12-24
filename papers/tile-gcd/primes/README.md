# Tiles whose side is not a multiple of *m*

Lean proofs for version 7 of *Odd tiles and the gcd of a perfect squared square*. They build on the [main project](../) of this repository, which has the statements of version 6, and on the filling lemma of [one-square-of-each-size](https://github.com/Sinity/one-square-of-each-size).

Squares with integer sides tile a rectangle. A tiling is *primitive* if the sides have gcd 1, and *perfect* if there are at least two tiles and all have different sides.

## What is proved in Lean

The statements are in [`TilePrimesChallenge.lean`](TilePrimesChallenge.lean) (namespace `TileGcd`, 14 theorems and seven definitions), the proofs in [`TilePrimes`](TilePrimes/).

| Lean name | Statement |
|---|---|
| `ten_nonmult_four_square` | Primitive perfect squared squares: at least 10 sides are not divisible by 4. |
| `delete_nine_not_four` | Perfect squared squares: deleting at most 9 tiles never multiplies the gcd by a multiple of 4. |
| `corner_law` | Signed count of the tile corners in one residue class modulo *m* on both axes. The proof of the bound ten uses it for *m* = 4. |
| `Packed.rigid` | Move the lines of a tiling so that every tile stays a square; then the motion is a change of scale. Real sides, equal tiles allowed. |
| `Repeated.modulus_bound_rect` | Equal tiles allowed. If *m* divides a side of the rectangle or of a tile, and *k* tiles have a side not divisible by *m*, then *m* divides *D* · gcd for some 0 < *D* ≤ C(*k*, ⌊*k*/2⌋). |
| `Repeated.prime_le_rect` | For a prime *p* that does not divide all sides: *p* ≤ C(*k*, ⌊*k*/2⌋) < 2^*k*. |
| `Repeated.delete_factor_le_rect` | Deleting *d* tiles, but not all, from any tiled rectangle multiplies the gcd by at most C(*d*, ⌊*d*/2⌋). |
| `least_nonmult` | The least number of sides not divisible by *m* is the same for primitive perfect squared squares with side divisible by *m* and for primitive perfect squared rectangles with both sides divisible by *m*. |
| `squareCounts_eq`, `exists_square` | More precisely: the same numbers occur, and the square can use all sides of the rectangle and otherwise only multiples of *m*. |
| `least_nonmult_four` | For *m* = 4 this least number is ten, eleven or twelve. |
| `Witness.twelve_four_rect`, `Witness.twelve_four_square` | A 1040 × 1048 rectangle of 18 different squares with exactly twelve sides not divisible by 4, and the existence of a square with twelve. |
| `Witness.nine_odd_order` | The square of side 139 with exactly nine odd sides, now stated with its order 23. |

Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used, with no `sorry` and no `native_decide`.

## The idea of the large moduli

Let the vertical and horizontal lines of the tiling move by amounts that depend only on their positions modulo *m*. Tiles whose side is a multiple of *m* then keep their size, and each other tile gives one linear equation. By rigidity the only real solution is zero, so some square system of these equations has a determinant *D* ≠ 0. Modulo *m* the positions themselves are a solution, so *m* divides *D* times every side. Each row of the matrix consists of two differences of unit vectors, and this bounds *D* by a binomial coefficient.

## Checking it

In this folder:

```sh
lake exe cache get
lake build TileGcd.Zero && lake build TileGcd.One   # two long computations of the main project, one at a time
lake build                                          # everything; TilePrimesCheck.lean prints the axiom report
export PATH="$(lean --print-prefix)/bin:$PATH"          # Comparator needs nanoda_bin from the toolchain
lake comparator --config comparator.json            # TilePrimesChallenge.lean against the proofs
```

Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module. The modules of this folder were compiled from scratch; the main project, one-square-of-each-size and Mathlib came from earlier builds of the same commits. This took about six minutes and 2.6 GB on a busy machine. Comparator accepted the 14 statements, with the Lean kernel and NanoDa.

## Contributions

Sinity directed the project. Anthropic Claude (Fable 5.2, Opus 5.6) developed the mathematics, the Lean proofs and the text. No human mathematical review is claimed. The method for large moduli is close to work of Perrier, and earlier bounds of this kind are due to Conway and Kenyon; the paper gives the references.

Licensed under Apache-2.0 ([`LICENSE`](../LICENSE)).
