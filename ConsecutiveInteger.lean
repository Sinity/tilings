module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squares with integer sides can be placed at integer coordinates

Squares with integer sides tile a rectangle. If all coordinates are rounded down, then each square
stays in the rounded rectangle and the squares stay disjoint, because their sides are integers. A
count of unit cells shows that the rounded rectangle has at least the area of the squares. So it
has the same area as the original one, and the rounded squares tile it.
-/

public section

open Finset

/-- Disjoint squares in a rectangle, all with integer coordinates, have at most its area. -/
theorem sum_sq_le_of_packing {S : Finset ℕ} {a b : ℕ} {x y : ℕ → ℕ}
    (inside : ∀ i ∈ S, x i + i ≤ a ∧ y i + i ≤ b)
    (disjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i)) :
    ∑ i ∈ S, i ^ 2 ≤ a * b := by
  let cells (i : ℕ) := Ico (x i) (x i + i) ×ˢ Ico (y i) (y i + i)
  have card (i : ℕ) : #(cells i) = i ^ 2 := by simp [cells, sq]
  have h : (S : Set ℕ).PairwiseDisjoint cells := by
    refine fun i hi j hj hij ↦ disjoint_left.mpr fun c hc hc' ↦ ?_
    simp only [cells, mem_product, mem_Ico] at hc hc'
    have := disjoint i hi j hj hij
    omega
  calc ∑ i ∈ S, i ^ 2 = #(S.biUnion cells) := by rw [card_biUnion h, sum_congr rfl fun i _ ↦ card i]
    _ ≤ #(range a ×ˢ range b) := by
      refine card_le_card (biUnion_subset.mpr fun i hi c hc ↦ ?_)
      simp only [cells, mem_product, mem_Ico, mem_range] at hc ⊢
      have := inside i hi
      omega
    _ = a * b := by simp

/-- **Integer coordinates.** If squares with sides in `S` tile a rectangle, they tile a rectangle
with all coordinates natural numbers. -/
theorem exists_nat_tiling {S : Finset ℕ} {a b : ℝ} {x y : ℕ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (inside : ∀ i ∈ S, 0 ≤ x i ∧ x i + (i : ℝ) ≤ a ∧ 0 ≤ y i ∧ y i + (i : ℝ) ≤ b)
    (disjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (x i + (i : ℝ) ≤ x j ∨ x j + (j : ℝ) ≤ x i ∨ y i + (i : ℝ) ≤ y j ∨ y j + (j : ℝ) ≤ y i))
    (area : ∑ i ∈ S, (i : ℝ) ^ 2 = a * b) :
    ∃ (a' b' : ℕ) (x' y' : ℕ → ℕ), (a' : ℝ) = a ∧ (b' : ℝ) = b ∧
      (∀ i ∈ S, x' i + i ≤ a' ∧ y' i + i ≤ b') ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        (x' i + i ≤ x' j ∨ x' j + j ≤ x' i ∨ y' i + i ≤ y' j ∨ y' j + j ≤ y' i)) ∧
      ∑ i ∈ S, i ^ 2 = a' * b' := by
  have round {s t : ℝ} {i : ℕ} (hs : 0 ≤ s) (h : s + i ≤ t) : ⌊s⌋₊ + i ≤ ⌊t⌋₊ := by
    rw [← Nat.floor_add_natCast hs]
    exact Nat.floor_le_floor h
  have inside' (i) (hi : i ∈ S) : ⌊x i⌋₊ + i ≤ ⌊a⌋₊ ∧ ⌊y i⌋₊ + i ≤ ⌊b⌋₊ :=
    ⟨round (inside i hi).1 (inside i hi).2.1, round (inside i hi).2.2.1 (inside i hi).2.2.2⟩
  have disjoint' (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i ≠ j) :
      ⌊x i⌋₊ + i ≤ ⌊x j⌋₊ ∨ ⌊x j⌋₊ + j ≤ ⌊x i⌋₊ ∨ ⌊y i⌋₊ + i ≤ ⌊y j⌋₊ ∨ ⌊y j⌋₊ + j ≤ ⌊y i⌋₊ :=
    (disjoint i hi j hj hij).imp (round (inside i hi).1) <| .imp (round (inside j hj).1) <|
      .imp (round (inside i hi).2.2.1) (round (inside j hj).2.2.1)
  have h : a * b ≤ ⌊a⌋₊ * ⌊b⌋₊ := by
    rw [← area]
    exact_mod_cast sum_sq_le_of_packing inside' disjoint'
  have ha' := Nat.floor_le ha.le
  have hb' := Nat.floor_le hb.le
  have ea : (⌊a⌋₊ : ℝ) = a := by nlinarith
  have eb : (⌊b⌋₊ : ℝ) = b := by nlinarith
  refine ⟨_, _, fun i ↦ ⌊x i⌋₊, fun i ↦ ⌊y i⌋₊, ea, eb, inside', disjoint', ?_⟩
  have e : ((∑ i ∈ S, i ^ 2 : ℕ) : ℝ) = (⌊a⌋₊ * ⌊b⌋₊ : ℕ) := by
    push_cast
    rw [area, ea, eb]
  exact_mod_cast e
