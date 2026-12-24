module

public import TileGcd.Basic

@[expose] public section

/-!
# Rigidity

Assign every tile a virtual side `z i` that is at the same time a difference
of a potential `ξ` on horizontal coordinates and of a potential `η` on vertical
coordinates. Then `z` is proportional to the true sides (`rigid`). In
particular a virtual side vector that vanishes on one tile vanishes on all
(`rigid_zero`). This replaces the seam count in the rank step of the
determinant argument of `seven.md`; the determinant bound itself is not
formalized.
-/

namespace TileGcd
open Finset SquareParity

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

private lemma tele (ξ : ℕ → ℤ) (a i : ℕ) :
    ∑ p ∈ Ico a (a + i), (ξ (p + 1) - ξ p) = ξ (a + i) - ξ a := by
  induction i with
  | zero => simp
  | succ i ih =>
    show ∑ p ∈ Ico a (a + i + 1), (ξ (p + 1) - ξ p) = ξ (a + i + 1) - ξ a
    rw [sum_Ico_succ_top (Nat.le_add_right a i), ih]
    ring

/-- Virtual sides that are potential differences on both axes are proportional
to the true sides. -/
theorem rigid (h : Rect W H S x y) (ξ η z : ℕ → ℤ)
    (hx : ∀ i ∈ S, z i = ξ (x i + i) - ξ (x i))
    (hy : ∀ i ∈ S, z i = η (y i + i) - η (y i)) :
    ∀ i ∈ S, (W : ℤ) * z i = (ξ W - ξ 0) * i := by
  have sx : ∀ i ∈ S, ∑ p ∈ seg x i, (ξ (p + 1) - ξ p) = z i := fun i hi => by
    rw [hx i hi]
    exact tele ξ (x i) i
  have sy : ∀ i ∈ S, ∑ q ∈ seg y i, (η (q + 1) - η q) = z i := fun i hi => by
    rw [hy i hi]
    exact tele η (y i) i
  have one : ∀ (z' : ℕ → ℕ) (i : ℕ), ∑ _q ∈ seg z' i, (1 : ℤ) = i := fun z' i => by
    simp [seg]
  have e1 := weighted h (fun p => ξ (p + 1) - ξ p) (fun q => η (q + 1) - η q)
  have e2 := weighted h (fun p => ξ (p + 1) - ξ p) (fun _ => (1 : ℤ))
  have e3 := weighted h (fun _ => (1 : ℤ)) (fun q => η (q + 1) - η q)
  rw [sum_range_sub, sum_range_sub] at e1
  rw [sum_range_sub] at e2
  rw [sum_range_sub] at e3
  have E1 : ∑ i ∈ S, z i * z i = (ξ W - ξ 0) * (η H - η 0) := by
    rw [← e1]
    exact sum_congr rfl fun i hi => by rw [sx i hi, sy i hi]
  have E2 : ∑ i ∈ S, z i * (i : ℤ) = (ξ W - ξ 0) * H := by
    have : (∑ _q ∈ range H, (1 : ℤ)) = H := by simp
    rw [this] at e2
    rw [← e2]
    exact sum_congr rfl fun i hi => by rw [sx i hi, one y i]
  have E3 : ∑ i ∈ S, z i * (i : ℤ) = W * (η H - η 0) := by
    have : (∑ _q ∈ range W, (1 : ℤ)) = W := by simp
    rw [this] at e3
    rw [← e3]
    exact sum_congr rfl fun i hi => by rw [sy i hi, one x i, mul_comm]
  have E4 : ∑ i ∈ S, (i : ℤ) ^ 2 = W * H := by exact_mod_cast h.area
  have hrel : (W : ℤ) * (η H - η 0) = (ξ W - ξ 0) * H := E3.symm.trans E2
  have key : ∑ i ∈ S, ((W : ℤ) * z i - (ξ W - ξ 0) * i) ^ 2 = 0 := by
    have ex : ∀ i ∈ S, ((W : ℤ) * z i - (ξ W - ξ 0) * i) ^ 2 =
        (W : ℤ) ^ 2 * (z i * z i) - 2 * W * (ξ W - ξ 0) * (z i * (i : ℤ)) +
          (ξ W - ξ 0) ^ 2 * (i : ℤ) ^ 2 := fun i _ => by ring
    rw [sum_congr rfl ex, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      E1, E2, E4]
    linear_combination ((W : ℤ) * (ξ W - ξ 0)) * hrel
  intro i hi
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp key i hi
  have := pow_eq_zero_iff (two_ne_zero) |>.mp hz
  linarith

/-- A compatible virtual side vector that vanishes on one tile vanishes on all. -/
theorem rigid_zero (h : Rect W H S x y) (ξ η z : ℕ → ℤ)
    (hx : ∀ i ∈ S, z i = ξ (x i + i) - ξ (x i))
    (hy : ∀ i ∈ S, z i = η (y i + i) - η (y i))
    {j : ℕ} (hj : j ∈ S) (hz : z j = 0) : ∀ i ∈ S, z i = 0 := by
  have r := rigid h ξ η z hx hy
  have jpos : (0 : ℤ) < j := by exact_mod_cast (h.fits j hj).1
  have Wpos : (0 : ℤ) < W := by exact_mod_cast h.posW
  have hl : ξ W - ξ 0 = 0 := by
    have e := r j hj
    rw [hz, mul_zero] at e
    rcases mul_eq_zero.mp e.symm with e' | e'
    · exact e'
    · omega
  intro i hi
  have e := r i hi
  rw [hl, zero_mul] at e
  rcases mul_eq_zero.mp e with e' | e'
  · omega
  · exact e'

end TileGcd
