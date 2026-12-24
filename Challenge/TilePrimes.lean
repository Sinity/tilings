module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
# Tiles whose side is not a multiple of `m`

Squares with integer sides tile a rectangle. `Rect W H S x y` is a tiling by at least two squares
of different sides, `Repeated.SquareTiling W H s x y` one in which equal squares are allowed, and
`Packed` has real coordinates. A tiling is *primitive* if its sides have gcd one. A tile is a
*nonmultiple* of `m` if `m` does not divide its side. The statements:

* a primitive perfect squared square has at least ten nonmultiples of four, and deleting nine
  tiles never multiplies the gcd of the sides by a multiple of four;
* a modulus that divides a side of the rectangle or of a tile is at most
  `choose k (k / 2)` times the gcd, where `k` is the number of its nonmultiples, and deleting
  `d` tiles multiplies the gcd by at most `choose d (d / 2)`;
* the least number of nonmultiples of `m` is the same for squares with side divisible by `m` and
  for rectangles with both sides divisible by `m`; for `m = 4` it is ten, eleven or twelve.
-/

namespace TileGcd
open Finset

/-- A dissection of the `W × H` board into at least two squares of distinct positive integer
sides. The square of side `i` has lower left corner `(x i, y i)`. The squares lie in the board,
any two are separated along one axis, and their areas sum to the area of the board, so they
cover it. -/
structure Rect (W H : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ) : Prop where
  posW : 0 < W
  posH : 0 < H
  nontrivial : 2 ≤ S.card
  fits : ∀ i ∈ S, 0 < i ∧ x i + i ≤ W ∧ y i + i ≤ H
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i
  area : (∑ i ∈ S, i ^ 2) = W * H

/-- The sides that are not multiples of `m`. -/
def nonmult (m : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter fun i => ¬ m ∣ i

/-! ## Multiples of four -/

section four
variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- **Corners.** Count the lower left and upper right corners of the tiles with sign `1`, the
other two with sign `-1`, and only those whose coordinates are `a` and `b` modulo `m`. The sum
is the same as for the four corners of the board. -/
theorem corner_law (h : Rect W H S x y) (m a b : ℕ) :
    ∑ i ∈ S, ((if x i % m = a then (1 : ℤ) else 0) - (if (x i + i) % m = a then 1 else 0)) *
        ((if y i % m = b then 1 else 0) - (if (y i + i) % m = b then 1 else 0))
      = ((if 0 % m = a then 1 else 0) - (if W % m = a then 1 else 0)) *
        ((if 0 % m = b then 1 else 0) - (if H % m = b then 1 else 0)) := by
  sorry

/-- **Ten nonmultiples of four.** A primitive perfect squared square has at least ten sides that
are not multiples of four. -/
theorem ten_nonmult_four_square {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) :
    10 ≤ (nonmult 4 S).card := by
  sorry

/-- **Nine deletions.** Deleting at most nine tiles from a perfect squared square never multiplies
the gcd of the sides by a multiple of four. -/
theorem delete_nine_not_four {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 9) :
    ¬ 4 * S.gcd id ∣ (S \ D).gcd id := by
  sorry

end four

/-! ## Rigidity -/

/-- Squares of sides `s i` at `(x i, y i)`, inside a `W × H` rectangle and separated in pairs. -/
structure Packed {ι : Type*} (S : Finset ι) (s x y : ι → ℝ) (W H : ℝ) : Prop where
  fits : ∀ i ∈ S, (0 ≤ x i ∧ x i + s i ≤ W) ∧ (0 ≤ y i ∧ y i + s i ≤ H)
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    x i + s i ≤ x j ∨ x j + s j ≤ x i ∨ y i + s i ≤ y j ∨ y j + s j ≤ y i

/-- The positions of the lines on one axis: `0`, the far edge `W`, and both ends of every tile. -/
def lines {ι : Type*} (S : Finset ι) (s x : ι → ℝ) (W : ℝ) : Set ℝ :=
  {u | u = 0 ∨ u = W ∨ ∃ i ∈ S, u = x i ∨ u = x i + s i}

/-- **Rigidity.** Squares, some of them possibly equal, tile a `W × H` rectangle. Let `f` and `g`
be functions on the vertical and on the horizontal lines that are zero at `0` and have the same
increment along the two sides of every tile. Then both are multiplication by the same number. -/
theorem Packed.rigid {ι : Type*} {S : Finset ι} {s x y : ι → ℝ} {W H : ℝ}
    (h : Packed S s x y W H) (hs : ∀ i ∈ S, 0 < s i) (hW : 0 < W)
    (hH : 0 < H) (area : ∑ i ∈ S, s i ^ 2 = W * H) {f g : ℝ → ℝ} (f0 : f 0 = 0) (g0 : g 0 = 0)
    (sq : ∀ i ∈ S, f (x i + s i) - f (x i) = g (y i + s i) - g (y i)) :
    ∃ c : ℝ, (∀ u ∈ lines S s x W, f u = c * u) ∧ ∀ v ∈ lines S s y H, g v = c * v := by
  sorry

/-! ## Large moduli; equal squares are allowed -/

namespace Repeated

/-- A tiling of the `W × H` rectangle by squares with integer sides and
corners. Tiles are indexed by `ι`; equal sides are allowed. -/
structure SquareTiling {ι : Type*} [Fintype ι] (W H : ℕ) (s x y : ι → ℕ) : Prop where
  posW : 0 < W
  posH : 0 < H
  fits : ∀ i, 0 < s i ∧ x i + s i ≤ W ∧ y i + s i ≤ H
  apart : ∀ i j, i ≠ j →
    x i + s i ≤ x j ∨ x j + s j ≤ x i ∨ y i + s i ≤ y j ∨ y j + s j ≤ y i
  area : ∑ i, s i ^ 2 = W * H

variable {ι : Type*} [Fintype ι] {W H : ℕ} {s x y : ι → ℕ}

/-- The number of tiles whose side is not a multiple of `m`. -/
def nonmult (m : ℕ) (s : ι → ℕ) : ℕ := (univ.filter fun i => ¬ m ∣ s i).card

/-- **Moduli.** Let `m` divide `W`, or `H`, or the side of some tile. Then `m` divides `D * g`,
with `g` the gcd of the sides and `0 < D ≤ choose k (k / 2)`, `k` the number of tiles whose side
is not divisible by `m`. -/
theorem modulus_bound_rect (h : SquareTiling W H s x y) {m : ℕ}
    (hyp : m ∣ W ∨ m ∣ H ∨ ∃ i, m ∣ s i) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (nonmult m s).choose (nonmult m s / 2) ∧ m ∣ D * univ.gcd s := by
  sorry

/-- **Primes.** If a prime `p` divides `W`, or `H`, or the side of some tile, but not the sides of
all tiles, then `p ≤ choose k (k / 2) < 2 ^ k`, with `k` the number of tiles whose side is not
divisible by `p`. -/
theorem prime_le_rect (h : SquareTiling W H s x y) {p : ℕ} (pp : p.Prime)
    (hyp : p ∣ W ∨ p ∣ H ∨ ∃ i, p ∣ s i) (hn : ∃ i, ¬ p ∣ s i) :
    p ≤ (nonmult p s).choose (nonmult p s / 2) ∧
      (nonmult p s).choose (nonmult p s / 2) < 2 ^ nonmult p s := by
  sorry

/-- **Deletion.** Delete a set `A` of tiles, not all, from a tiled rectangle. The gcd of the
sides is multiplied by at most `choose |A| (|A| / 2)`. -/
theorem delete_factor_le_rect [DecidableEq ι] (h : SquareTiling W H s x y) {A : Finset ι}
    (hA : A ≠ univ) : ∃ q ≤ A.card.choose (A.card / 2), (univ \ A).gcd s = q * univ.gcd s := by
  sorry

end Repeated

/-! ## Squares and rectangles -/

/-- For every primitive perfect squared rectangle with both sides divisible by `m` there is a
primitive perfect squared square with side divisible by `m` that uses all sides of the rectangle
and has the same nonmultiples of `m`. -/
theorem exists_square {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ} (h : Rect W H S x y)
    (hg : S.gcd id = 1) {m : ℕ} (hW : m ∣ W)
    (hH : m ∣ H) : ∃ (n : ℕ) (S' : Finset ℕ) (x' y' : ℕ → ℕ), Rect n n S' x' y' ∧
      S'.gcd id = 1 ∧ m ∣ n ∧ S ⊆ S' ∧ nonmult m S' = nonmult m S := by
  sorry

/-- The numbers of tiles with side not divisible by `m` in the primitive perfect squared
rectangles with both sides divisible by `m`. -/
def rectCounts (m : ℕ) : Set ℕ :=
  {k | ∃ (W H : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ), Rect W H S x y ∧ S.gcd id = 1 ∧ m ∣ W ∧ m ∣ H ∧
    (nonmult m S).card = k}

/-- The numbers of tiles with side not divisible by `m` in the primitive perfect squared squares
with side divisible by `m`. -/
def squareCounts (m : ℕ) : Set ℕ :=
  {k | ∃ (n : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ), Rect n n S x y ∧ S.gcd id = 1 ∧ m ∣ n ∧
    (nonmult m S).card = k}

/-- Squares and rectangles have the same numbers of nonmultiples of `m`. -/
theorem squareCounts_eq (m : ℕ) : squareCounts m = rectCounts m := by
  sorry

/-- **Squares and rectangles.** The least number of tiles with side not divisible by `m` in a
primitive perfect squared square with side divisible by `m` exists, and it is also the least
number in a primitive perfect squared rectangle with both sides divisible by `m`. -/
theorem least_nonmult {m : ℕ} (hm : 0 < m) :
    ∃ k, IsLeast (squareCounts m) k ∧ IsLeast (rectCounts m) k := by
  sorry

/-- For the modulus four this least number is ten, eleven or twelve. -/
theorem least_nonmult_four : ∃ k, IsLeast (squareCounts 4) k ∧ IsLeast (rectCounts 4) k ∧
    10 ≤ k ∧ k ≤ 12 := by
  sorry

namespace Witness

/-- A primitive perfect squared rectangle of order 18 with both sides divisible by four and with
exactly the twelve listed sides not divisible by four. -/
theorem twelve_four_rect : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 1040 1048 S x y ∧ S.card = 18 ∧ S.gcd id = 1 ∧
      nonmult 4 S = {29, 33, 37, 70, 78, 150, 257, 273, 298, 477, 485, 563} ∧
      (nonmult 4 S).card = 12 := by
  sorry

/-- Some primitive perfect squared square with side divisible by four has exactly twelve sides
not divisible by four. -/
theorem twelve_four_square : ∃ (n : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect n n S x y ∧ S.gcd id = 1 ∧ 4 ∣ n ∧ (nonmult 4 S).card = 12 := by
  sorry

/-- A primitive perfect squared square of side 139 and order 23 with exactly nine odd sides. -/
theorem nine_odd_order : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 139 139 S x y ∧ S.card = 23 ∧ S.gcd id = 1 ∧ (nonmult 2 S).card = 9 := by
  sorry

end Witness

end TileGcd
