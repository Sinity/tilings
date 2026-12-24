module

public import Repeats.Half
public import Repeats.Energy
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The half-plane: rows

The signed sides in a half-plane are a function on `ℤ × ℤ` with integer values, and the sum of three
neighbours is zero. So deep in the half-plane, where the sides are small compared with the depth,
a power of `1 + E + E²` (`E` the shift) kills the rows.
-/

@[expose] public section

namespace Repeats
namespace Tiling
namespace HalfPlane
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

/-- The signed side at `(x, y)`. -/
noncomputable def val (x y : ℤ) : ℤ := (H.pos x y).a

theorem rel_val {y : ℤ} (hy : 1 ≤ H.depth y) (x : ℤ) : Rel H.val x y := by
  have := a_sum (H.clean_pos x y)
  rw [H.P_pos, H.Q_pos hy] at this
  exact this

theorem harm_val {y : ℤ} (hy : 2 ≤ H.depth y) (x : ℤ) : Harm H.val x y :=
  harm_of_rel fun a b _ _ h₁ h₂ => H.rel_val (by
    have := H.le_depth (y := y) (b := b) (n := 1) (abs_le.2 ⟨by omega, by omega⟩)
    omega) a

/-- **Rows deep in the half-plane.** If the sides in a square of radius `2 L k` are at most `N`,
and `N` is small compared with `L`, then the `k`-th power of `1 + E + E²` kills the row at a
corner of the square. -/
theorem iterate_S_val_eq_zero {k L N : ℕ} {x y : ℤ}
    (hy : (2 * L * k + 2 * k + 2 : ℕ) ≤ H.depth y)
    (bound : ∀ q ∈ box (x + k) (y + k) (2 * L * k), |H.val q.1 q.2| ≤ N)
    (small : 3 ^ k * ((4 * L * k + 1) ^ 2 * N ^ 2) < L ^ k) : S^[k] H.val x y = 0 := by
  have hK : (0 : ℤ) ≤ (2 * L * k : ℕ) := Int.natCast_nonneg _
  have deep : ∀ b : ℤ, |b - y| ≤ (2 * L * k + 2 * k : ℕ) → 2 ≤ H.depth b := fun b hb => by
    have := H.le_depth hb
    omega
  have harm : ∀ q ∈ box (x + k) (y + k) (2 * L * k + k), Harm H.val q.1 q.2 := by
    intro q hq
    simp only [box, Finset.mem_product, Finset.mem_Icc] at hq
    exact H.harm_val (deep q.2 (abs_le.2 ⟨by omega, by omega⟩)) q.1
  have zero := iterate_D_eq_zero harm bound small
  rw [iterate_D_eq k (x + k) (y + k) fun a b _ _ h₁ h₂ => H.rel_val (by
    have := deep b (abs_le.2 ⟨by omega, by omega⟩)
    omega) a, add_sub_cancel_right, add_sub_cancel_right] at zero
  exact zero

/-- The same for sides that are at most a power `D` of the size of the square: the power `2 D + 3`
of `1 + E + E²` kills the row. -/
theorem iterate_S_val_eq_zero_of_pow {C D L : ℕ} {x y : ℤ}
    (hL : 3 ^ (2 * D + 3) * 25 * (2 * D + 3) ^ 2 * C ^ 2 < L)
    (hy : (2 * L * (2 * D + 3) + 2 * (2 * D + 3) + 2 : ℕ) ≤ H.depth y)
    (bound : ∀ q ∈ box (x + (2 * D + 3 : ℕ)) (y + (2 * D + 3 : ℕ)) (2 * L * (2 * D + 3)),
      |H.val q.1 q.2| ≤ (C * L ^ D : ℕ)) : S^[2 * D + 3] H.val x y = 0 := by
  refine H.iterate_S_val_eq_zero hy bound ?_
  have hL' : 1 ≤ L := by omega
  calc 3 ^ (2 * D + 3) * ((4 * L * (2 * D + 3) + 1) ^ 2 * (C * L ^ D) ^ 2)
      ≤ 3 ^ (2 * D + 3) * ((5 * L * (2 * D + 3)) ^ 2 * (C * L ^ D) ^ 2) := by
        gcongr
        nlinarith [Nat.mul_le_mul hL' (show 1 ≤ 2 * D + 3 by omega)]
    _ = 3 ^ (2 * D + 3) * 25 * (2 * D + 3) ^ 2 * C ^ 2 * L ^ (2 * D + 2) := by ring
    _ < L * L ^ (2 * D + 2) := mul_lt_mul_of_pos_right hL (pow_pos hL' _)
    _ = L ^ (2 * D + 3) := by ring

/-! ### The last power of `1 + E + E²` that does not kill the rows -/

end HalfPlane
end Tiling
end Repeats
