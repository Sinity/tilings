module

public import Repeats.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The half-plane: a power of `1 + E + E²` kills the rows of a sector

In a sector the sides are at most a power of the depth (`exists_abs_val_le`), and a square whose
radius is a fixed part of its depth lies in a wider sector. So a power of `1 + E + E²` kills the
rows of the sector from some depth on.
-/

@[expose] public section

namespace Repeats
namespace Tiling
namespace HalfPlane
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

/-- **A power of `1 + E + E²` kills the rows of a sector.** -/
theorem exists_iterate_S_val_eq_zero (s : ℕ) : ∃ k d₁ : ℕ, ∀ x y : ℤ, d₁ ≤ H.depth y →
    |x| ≤ s * H.depth y → S^[k] H.val x y = 0 := by
  obtain ⟨C, D, d₀, hval⟩ := H.exists_abs_val_le (s + 1)
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * D + 3 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 4 * k * (s + 2) := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = C * (4 * m) ^ D := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 3 ^ k * 25 * k ^ 2 * C' ^ 2 := ⟨_, rfl⟩
  refine ⟨k, 2 * d₀ + 4 * k + 4 + m * (K + 2), fun x y hy hx => ?_⟩
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) hy)
  rw [hd] at hy hx
  have hy' : 2 * d₀ + 4 * k + 4 + m * (K + 2) ≤ d := by exact_mod_cast hy
  obtain ⟨L, hL⟩ : ∃ L, L = d / m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * L * k := ⟨_, rfl⟩
  have m_pos : 0 < m := hm ▸ Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  have hKm : m * (K + 1) ≤ m * (K + 2) := Nat.mul_le_mul_left m (by omega)
  have hKL : K < L := by
    rw [hL]
    exact (Nat.le_div_iff_mul_le m_pos).2 ((Nat.mul_comm _ _).trans_le (hKm.trans (by omega)))
  have hmL : m * L ≤ d := hL ▸ Nat.mul_div_le d m
  have hQ : (s + 2) * (2 * P) = m * L := by
    rw [hP, hm]
    ring
  have hR : (s + 2) * (2 * k) ≤ m := by
    calc (s + 2) * (2 * k) ≤ (s + 2) * (4 * k) := Nat.mul_le_mul_left _ (by omega)
      _ = m := by rw [hm]; ring
  have hm' : m ≤ m * (K + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hQR : (s + 2) * (k + P) ≤ d := by
    have e : 2 * ((s + 2) * (k + P)) = (s + 2) * (2 * k) + (s + 2) * (2 * P) := by ring
    omega
  have h2 : 2 * (k + P) ≤ d := (Nat.mul_le_mul_right _ (by omega : 2 ≤ s + 2)).trans hQR
  have hd2 : 2 * d ≤ 4 * m * L := by
    have e : 4 * m * L = 4 * (m * L) := by ring
    have mod := Nat.div_add_mod d m
    have lt := Nat.mod_lt d m_pos
    have le : m ≤ m * L := Nat.le_mul_of_pos_right _ (by omega)
    rw [← hL] at mod
    omega
  have hyL : ((2 * L * k + 2 * k + 2 : ℕ) : ℤ) ≤ H.depth y := by
    rw [hd, ← hP]
    exact_mod_cast (by omega : P + 2 * k + 2 ≤ d)
  have bound : ∀ q ∈ box (x + (k : ℕ)) (y + (k : ℕ)) (2 * L * k),
      |H.val q.1 q.2| ≤ (C' * L ^ D : ℕ) := by
    intro q hq
    rw [← hP] at hq
    simp only [box, Finset.mem_product, Finset.mem_Icc] at hq
    have lo := H.le_depth (y := y) (b := q.2) (n := k + P)
      (abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩)
    have hi := H.le_depth (y := q.2) (b := y) (n := k + P)
      (abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩)
    rw [hd] at lo hi
    push_cast at lo hi
    obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ H.depth q.2 by omega)
    rw [he] at lo hi
    have h₂ : ((s : ℤ) + 2) * (k + P) ≤ d := by exact_mod_cast hQR
    have key : (s : ℤ) * d + (k + P) ≤ ((s + 1 : ℕ) : ℤ) * e := by
      push_cast
      have := mul_le_mul_of_nonneg_left (show (d : ℤ) - (k + P) ≤ e by omega)
        (show (0 : ℤ) ≤ s + 1 by positivity)
      linarith
    rw [abs_le] at hx
    have hv := hval e q.1 q.2 (by omega) he (abs_le.2 ⟨by linarith, by linarith⟩)
    have le : C * e ^ D ≤ C' * L ^ D := by
      rw [hC', mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact hv.trans (by exact_mod_cast le)
  subst hk
  exact H.iterate_S_val_eq_zero_of_pow (hK ▸ hKL) hyL bound

end HalfPlane
end Tiling
end Repeats
