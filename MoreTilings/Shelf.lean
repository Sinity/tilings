module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Packing squares in shelves

Squares of sides at most `s` and total area at most `d ^ 2` fit into a square of side `s + d`:
sort them by size and put them side by side on shelves, a new shelf whenever the next
square does not fit. This is the argument of Meir and Moser.
-/

@[expose] public section

namespace MoreTilings
open Finset

variable {ι : Type}

/-- The squares `i` and `j` of sides `a i` and `a j` at the given positions do not overlap. -/
def Apart (a px py : ι → ℕ) (i j : ι) : Prop :=
  px i + a i ≤ px j ∨ px j + a j ≤ px i ∨ py i + a i ≤ py j ∨ py j + a j ≤ py i

/-- Place the squares of the list `l`, in decreasing order. The current shelf starts at height `y`,
has height `h` and is used up to `x`. `P` is the area of the earlier shelves and `Q` that of
the current one. -/
theorem exists_shelves (a : ι → ℕ) (s d : ℕ) (l : List ι) (hn : l.Nodup)
    (hl : l.Pairwise fun i j => a j ≤ a i) (x y h P Q : ℕ)
    (ha : ∀ i ∈ l, a i ≤ h ∧ a i ≤ s ∧ x * a i ≤ Q) (hP : (y + h) * d ≤ s * d + P) :
    ∃ px py : ι → ℕ, (∀ i ∈ l, (py i = y ∧ x ≤ px i ∨ y + h ≤ py i) ∧ px i + a i ≤ s + d ∧
        (py i + a i) * d ≤ s * d + P + Q + (l.map fun i => a i ^ 2).sum) ∧
      l.Pairwise (Apart a px py) := by
  classical
  induction l generalizing x y h P Q with
  | nil => exact ⟨fun _ => 0, fun _ => 0, by simp, .nil⟩
  | cons i l ih =>
    obtain ⟨hil, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨hi, hl⟩ := List.pairwise_cons.1 hl
    obtain ⟨h1, h2, h3⟩ := ha i List.mem_cons_self
    have hne (j : ι) (hj : j ∈ l) : j ≠ i := fun e => hil (e ▸ hj)
    have hsq (j : ι) (hj : j ∈ l) : a i * a j ≤ a i ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (hi j hj)
    -- put the square `i` at `(X, Z)` before the others
    have put (px py : ι → ℕ) (X Z : ℕ) (hX : X + a i ≤ s + d)
        (hZ : (Z + a i) * d ≤ s * d + P + Q)
        (hpos : Z = y ∧ x ≤ X ∨ y + h ≤ Z)
        (H : ∀ j ∈ l, (py j = y ∧ x ≤ px j ∨ y + h ≤ py j) ∧ px j + a j ≤ s + d ∧
          (py j + a j) * d ≤ s * d + P + Q + (a i ^ 2 + (l.map fun i => a i ^ 2).sum) ∧
          (X + a i ≤ px j ∨ Z + a i ≤ py j))
        (Hl : l.Pairwise (Apart a px py)) :
        ∃ px py : ι → ℕ, (∀ j ∈ i :: l, (py j = y ∧ x ≤ px j ∨ y + h ≤ py j) ∧
            px j + a j ≤ s + d ∧
            (py j + a j) * d ≤ s * d + P + Q + ((i :: l).map fun i => a i ^ 2).sum) ∧
          (i :: l).Pairwise (Apart a px py) := by
      refine ⟨Function.update px i X, Function.update py i Z, ?_, ?_⟩
      · intro j hj
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hj with rfl | hj
        · simp only [Function.update_self]
          exact ⟨hpos, hX, by omega⟩
        · simp only [Function.update_of_ne (hne j hj)]
          obtain ⟨g1, g2, g3, -⟩ := H j hj
          exact ⟨g1, g2, g3⟩
      · refine List.pairwise_cons.2 ⟨fun j hj => ?_, Hl.imp_of_mem fun {j j'} hj hj' g => ?_⟩
        · simp only [Apart, Function.update_self, Function.update_of_ne (hne j hj)]
          rcases (H j hj).2.2.2 with g | g
          · exact Or.inl g
          · exact Or.inr (Or.inr (Or.inl g))
        · simpa only [Apart, Function.update_of_ne (hne j hj),
            Function.update_of_ne (hne j' hj')] using g
    by_cases hx : x + a i ≤ s + d
    · -- the square fits on the current shelf
      obtain ⟨px, py, H, Hl⟩ := ih hn hl (x + a i) y h P (Q + a i ^ 2) (by
        intro j hj
        obtain ⟨g1, g2, g3⟩ := ha j (List.mem_cons_of_mem _ hj)
        have := hsq j hj
        refine ⟨g1, g2, ?_⟩
        rw [Nat.add_mul]
        omega) hP
      refine put px py x y hx ?_ (Or.inl ⟨rfl, le_rfl⟩) ?_ Hl
      · have : (y + a i) * d ≤ (y + h) * d := Nat.mul_le_mul_right _ (by omega)
        omega
      · intro j hj
        obtain ⟨g1, g2, g3⟩ := H j hj
        refine ⟨?_, g2, by omega, ?_⟩ <;> rcases g1 with g1 | g1 <;> omega
    · -- a new shelf
      have hd : d * a i ≤ x * a i := Nat.mul_le_mul_right _ (by omega)
      have hP' : (y + h + a i) * d ≤ s * d + (P + Q) := by
        rw [Nat.add_mul, Nat.mul_comm (a i)]
        omega
      obtain ⟨px, py, H, Hl⟩ := ih hn hl (a i) (y + h) (a i) (P + Q) (a i ^ 2) (by
        intro j hj
        exact ⟨hi j hj, (ha j (List.mem_cons_of_mem _ hj)).2.1, hsq j hj⟩) hP'
      refine put px py 0 (y + h) (by omega) (by omega) (Or.inr le_rfl) ?_ Hl
      intro j hj
      obtain ⟨g1, g2, g3⟩ := H j hj
      refine ⟨?_, g2, by omega, ?_⟩ <;> rcases g1 with g1 | g1 <;> omega

/-- Squares of sides at most `s` and total area at most `d ^ 2` fit into a square of side
`s + d`. -/
theorem exists_packing [Fintype ι] (a : ι → ℕ) {s d : ℕ} (hd : 0 < d) (hs : ∀ i, a i ≤ s)
    (harea : ∑ i, a i ^ 2 ≤ d ^ 2) :
    ∃ px py : ι → ℕ, (∀ i, px i + a i ≤ s + d ∧ py i + a i ≤ s + d) ∧
      ∀ i j, i ≠ j → Apart a px py i j := by
  let l : List ι := (univ : Finset ι).toList.mergeSort fun i j => decide (a j ≤ a i)
  have hperm : l.Perm (univ : Finset ι).toList := List.mergeSort_perm _ _
  have hmem (i : ι) : i ∈ l := hperm.mem_iff.2 (by simp)
  have hsorted : l.Pairwise fun i j => a j ≤ a i := by
    have := List.pairwise_mergeSort (le := fun i j : ι => decide (a j ≤ a i))
      (fun i j k h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun i j => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (univ : Finset ι).toList
    exact this.imp fun h => by simpa using h
  have hsum : (l.map fun i => a i ^ 2).sum = ∑ i, a i ^ 2 := by
    rw [(hperm.map _).sum_eq, sum_map_toList]
  obtain ⟨px, py, H, Hl⟩ := exists_shelves a s d l (hperm.nodup_iff.2 (nodup_toList _)) hsorted
    0 0 s 0 0 (fun i _ => ⟨hs i, hs i, by simp⟩) (by simp)
  refine ⟨px, py, fun i => ⟨(H i (hmem i)).2.1, ?_⟩, fun i j hij => ?_⟩
  · have h1 := (H i (hmem i)).2.2
    rw [hsum] at h1
    refine Nat.le_of_mul_le_mul_right ?_ hd
    calc
      (py i + a i) * d ≤ s * d + d ^ 2 := by omega
      _ = (s + d) * d := by ring
  · have : Std.Symm (Apart a px py) := ⟨fun i j h => by unfold Apart at h ⊢; omega⟩
    exact Hl.forall (hmem i) (hmem j) hij

end MoreTilings
