module

public import ConnectedSquares.Example
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four Fibonacci sequences

The sides of the squares in all rounds are the terms with positive index of four sequences with
`side c (i + 2) = side c (i + 1) + side c i`. They are different from each other and from the 94
sides of `core`: modulo 3571 the sequences have period 34 and no common value.
-/

@[expose] public section

namespace ConnectedPlane

open ConnectedSquares

def side₀ : Fin 4 → ℕ := ![315, 1019, 3523, 195]

def side₁ : Fin 4 → ℕ := ![659, 1747, 5750, 362]

/-- The sequence number `c` starts with `side₀ c, side₁ c`. -/
def side (c : Fin 4) (i : ℕ) : ℕ := (side₁ c - side₀ c) * Nat.fib i + side₀ c * Nat.fib (i + 1)

lemma side_add (c : Fin 4) (i : ℕ) : side c (i + 2) = side c (i + 1) + side c i := by
  simp only [side, Nat.fib_add_two]
  ring

-- Otherwise `omega` unfolds the terms when it compares them.
attribute [irreducible] side

lemma side_lt (c : Fin 4) (i : ℕ) : 0 < side c i ∧ side c i < side c (i + 1) := by
  induction i with
  | zero => revert c; decide +kernel
  | succ i ih =>
    rw [show i + 1 + 1 = i + 2 by rfl, side_add]
    omega

lemma side_strictMono (c : Fin 4) : StrictMono (side c) :=
  strictMono_nat_of_lt_succ fun i ↦ (side_lt c i).2

/-- One period of each sequence modulo 3571. -/
def residues : Fin 4 → List ℕ := ![
  [315, 659, 974, 1633, 2607, 669, 3276, 374, 79, 453, 532, 985, 1517, 2502, 448, 2950, 3398,
    2777, 2604, 1810, 843, 2653, 3496, 2578, 2503, 1510, 442, 1952, 2394, 775, 3169, 373, 3542,
    344],
  [1019, 1747, 2766, 942, 137, 1079, 1216, 2295, 3511, 2235, 2175, 839, 3014, 282, 3296, 7, 3303,
    3310, 3042, 2781, 2252, 1462, 143, 1605, 1748, 3353, 1530, 1312, 2842, 583, 3425, 437, 291,
    728],
  [3523, 2179, 2131, 739, 2870, 38, 2908, 2946, 2283, 1658, 370, 2028, 2398, 855, 3253, 537, 219,
    756, 975, 1731, 2706, 866, 1, 867, 868, 1735, 2603, 767, 3370, 566, 365, 931, 1296, 2227],
  [195, 362, 557, 919, 1476, 2395, 300, 2695, 2995, 2119, 1543, 91, 1634, 1725, 3359, 1513, 1301,
    2814, 544, 3358, 331, 118, 449, 567, 1016, 1583, 2599, 611, 3210, 250, 3460, 139, 28, 167]]

lemma residues_add : ∀ c, ∀ k < 34, (residues c).getD ((k + 2) % 34) 0 =
    ((residues c).getD ((k + 1) % 34) 0 + (residues c).getD k 0) % 3571 := by
  decide +kernel

lemma residues_mem : ∀ c, ∀ k < 34, (residues c).getD k 0 ∈ residues c := by
  decide +kernel

lemma residues_disjoint : ∀ c d, c ≠ d → ∀ a ∈ residues c, a ∉ residues d := by
  decide +kernel

lemma core_residues : ∀ q ∈ core, ∀ c, q.1 % 3571 ∈ residues c → q.1 < side₁ c := by
  decide +kernel

lemma side_mod (c : Fin 4) (i : ℕ) : side c i % 3571 ∈ residues c := by
  have key : ∀ i, side c i % 3571 = (residues c).getD (i % 34) 0 ∧
      side c (i + 1) % 3571 = (residues c).getD ((i + 1) % 34) 0 := by
    intro i
    induction i with
    | zero => revert c; decide +kernel
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have h := residues_add c (i % 34) (Nat.mod_lt _ (by omega))
      rw [show (i % 34 + 2) % 34 = (i + 1 + 1) % 34 by omega,
        show (i % 34 + 1) % 34 = (i + 1) % 34 by omega] at h
      rw [show i + 1 + 1 = i + 2 by rfl, side_add, Nat.add_mod, ih.1, ih.2]
      exact h.symm
  exact (key i).1 ▸ residues_mem c _ (Nat.mod_lt _ (by omega))

/-- All terms are different. -/
lemma side_inj {c d : Fin 4} {i j : ℕ} : side c i = side d j ↔ c = d ∧ i = j := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  by_cases hcd : c = d
  · subst hcd
    exact ⟨rfl, (side_strictMono c).injective h⟩
  · exact absurd (h ▸ side_mod d j) (residues_disjoint c d hcd _ (side_mod c i))

/-- The terms with positive index are not used in `core`. -/
lemma side_ne_core {q : ℕ × ℤ × ℤ} (hq : q ∈ core) (c : Fin 4) (i : ℕ) : q.1 ≠ side c (i + 1) := by
  intro h
  have h₁ := core_residues q hq c (h ▸ side_mod c (i + 1))
  have h₂ := (side_strictMono c).monotone (show 1 ≤ i + 1 by omega)
  have h₃ : ∀ c, side c 1 = side₁ c := by decide +kernel
  rw [h₃] at h₂
  omega

/-- The inequalities that make every round possible. -/
lemma side_bounds (i : ℕ) : side 0 (i + 1) + 600 ≤ side 2 i ∧ side 1 (i + 1) + 600 ≤ side 2 i ∧
    side 3 i + 68 ≤ side 0 i ∧ side 3 (i + 1) ≤ side 1 i := by
  have key : ∀ i, (side 0 (i + 1) + 600 ≤ side 2 i ∧ side 1 (i + 1) + 600 ≤ side 2 i ∧
      side 3 i + 68 ≤ side 0 i ∧ side 3 (i + 1) ≤ side 1 i) ∧
      side 0 (i + 2) + 600 ≤ side 2 (i + 1) ∧ side 1 (i + 2) + 600 ≤ side 2 (i + 1) ∧
      side 3 (i + 1) + 68 ≤ side 0 (i + 1) ∧ side 3 (i + 2) ≤ side 1 (i + 1) := by
    intro i
    induction i with
    | zero => decide +kernel
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      simp only [side_add _ (i + 1), side_add _ i, add_assoc, Nat.reduceAdd] at ih ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  exact (key i).1

/-- The sizes of the missing corner pieces have bounded ratios. -/
def Balanced (i : ℕ) : Prop :=
  5 * side 3 i + 268 ≤ 3 * side 0 i ∧ side 0 i ≤ 3 * side 3 i ∧
  side 1 i + 599 ≤ 4 * (side 0 i + side 3 i) ∧
  side 0 i + side 3 i + 4 * side 3 (i + 1) ≤ 4 * side 1 i ∧
  side 2 i + 67 ≤ side 1 (i + 1) + 4 * (side 0 i + side 3 i) ∧
  side 0 i + side 3 i + 4 * side 1 (i + 1) ≤ 4 * side 2 i ∧
  side 2 (i + 1) ≤ side 0 (i + 1) + 11 * (side 0 i + side 3 i) ∧
  side 0 (i + 1) + 599 + 2 * (side 0 i + side 3 i) ≤ side 2 (i + 1)

lemma balanced (i : ℕ) : Balanced (i + 4) := by
  have key : ∀ i, Balanced (i + 4) ∧ Balanced (i + 5) := by
    intro i
    induction i with
    | zero => unfold Balanced; decide +kernel
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have h := fun c ↦ side_add c (i + 4)
      have h' := fun c ↦ side_add c (i + 5)
      simp only [add_assoc, Nat.reduceAdd] at h h'
      simp only [Balanced, add_assoc, Nat.reduceAdd, h', h] at ih ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  exact (key i).1

lemma pow_le_side (c : Fin 4) (j : ℕ) : 2 ^ j ≤ side c (2 * j) := by
  induction j with
  | zero => exact (side_lt c 0).1
  | succ j ih =>
    have := side_add c (2 * j)
    have := side_lt c (2 * j)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_succ]
    omega

end ConnectedPlane
