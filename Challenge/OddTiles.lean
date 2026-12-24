module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

/-!
# Odd tiles in a perfect squared square

The board and all tiles are axis-parallel squares on the integer grid.
The side lengths are distinct and have greatest common divisor one.
The lower bound applies to both simple and compound tilings.
The two examples come from published tables. See the README for sources.
-/

namespace SquareParity
open Finset

/-- The subset of the tile sizes that are odd. -/
@[expose] def odds (S : Finset ℕ) : Finset ℕ := S.filter fun i => i % 2 = 1

/-- A nontrivial perfect tiling of an n by n board. Indexing by the finite set
of side lengths S enforces distinctness. The lower left corner of tile i is
(x i, y i). Positive contained squares have disjoint interiors and total area
equal to the board area, so cover the board. -/
@[expose] def Tiling (n : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ) : Prop :=
  0 < n ∧ 2 ≤ S.card ∧
  (∀ i ∈ S, 0 < i ∧ x i + i ≤ n ∧ y i + i ≤ n) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i) ∧
  (∑ i ∈ S, i ^ 2) = n ^ 2

/-- All primitive perfect tilings have at least eight odd tiles if the board side is even, and nine if it is odd. -/
theorem lowerBound {n : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}
    (ht : Tiling n S x y) (hg : S.gcd id = 1) :
    8 + n % 2 ≤ (odds S).card := by
  sorry

/-- An even board of side 110 attains the bound. -/
theorem example110 : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Tiling 110 S x y ∧ S.gcd id = 1 ∧ (odds S).card = 8 := by
  sorry

/-- An odd board of side 139 attains the bound. -/
theorem example139 : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Tiling 139 S x y ∧ S.gcd id = 1 ∧ (odds S).card = 9 := by
  sorry

end SquareParity
