module

public import ConsecutiveSquares
import ConsecutiveInteger

/-!
# Consecutive squares in disjoint rectangles, with integer coordinates

`Consecutive.all_large` in `ConsecutiveSquares.lean` has real coordinates. Here all coordinates and the sides
of the rectangles are natural numbers.
-/

public section

namespace ConsecutiveInteger

open Finset

/-- The squares with side lengths in `S` tile some rectangle `[0,a] x [0,b]`, and the corner
`(x i, y i)` of each square has integer coordinates. The squares lie in the rectangle, do not overlap
and have its total area, so they cover it. -/
@[expose] def Tiles (S : Finset ℕ) : Prop :=
  ∃ (a b : ℕ) (x y : ℕ → ℕ), 0 < a ∧ 0 < b ∧
    (∀ i ∈ S, x i + i ≤ a ∧ y i + i ≤ b) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i)) ∧
    ∑ i ∈ S, i ^ 2 = a * b

/-- A partition of the side lengths 1 through n into at least two disjoint groups. Each group has at
least two elements and tiles its own rectangle, with integer coordinates. -/
@[expose] def PartitionAt (n : ℕ) : Prop :=
  ∃ P : Finset (Finset ℕ), 2 ≤ P.card ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
    P.sup id = Finset.Icc 1 n ∧ ∀ S ∈ P, 2 ≤ S.card ∧ Tiles S

/-- Every sufficiently long initial segment of side lengths works, with integer coordinates. -/
theorem all_large : ∃ n₀ : ℕ, ∀ n ≥ n₀, PartitionAt n := by
  obtain ⟨n₀, h⟩ := Consecutive.all_large
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨P, h1, h2, h3, h4⟩ := h n hn
  refine ⟨P, h1, h2, h3, fun S hS ↦ ⟨(h4 S hS).1, ?_⟩⟩
  obtain ⟨a, b, x, y, ha, hb, inside, disjoint, area⟩ := (h4 S hS).2
  obtain ⟨a', b', x', y', rfl, rfl, h⟩ := exists_nat_tiling ha hb inside disjoint area
  exact ⟨a', b', x', y', by exact_mod_cast ha, by exact_mod_cast hb, h⟩

end ConsecutiveInteger

#print axioms ConsecutiveInteger.all_large
