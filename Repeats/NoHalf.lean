module

public import Repeats.Directions
public import Repeats.Kill
public import Repeats.Linear
public import Repeats.Position
public import Repeats.Quadratic
public import Repeats.Wedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No half-plane

Let every side be used at most `M` times. Some power of `1 + E + E²` kills the rows of a sector of
the half-plane. Take the least one, say the power `m + 1`. For `m ≤ 2` this contradicts the bound
`M` (`Kills.false_of_two`, `Kills.false_of_three`). For `m ≥ 3` the corners have constant
differences of order `m + 1` on the cones, with the values `κ ρ ^ j`. So along a ray of direction
`(p, r)` the height `Re (-z / κ)` of the corners is a polynomial of degree `m + 1` with leading
coefficient `-Re ((p + r ρ) ^ (m + 1))`. There are four directions on which this coefficient has
the signs `-`, `+`, `-`, `+`, and no height is bounded above on the first and on the third
direction and unbounded on the second and on the fourth one (`Class.false_of_ne_zero`). So a
tiling with the bound `M` contains no half-plane (`false_of_bound`).
-/

@[expose] public section

namespace Repeats
open Triangles

theorem re_neg_inv_mul {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ) : (-κ⁻¹ * (κ * z * ρ ^ 0)).re = -z.re := by
  rw [pow_zero, mul_one, neg_mul, inv_mul_cancel_left₀ hκ, Complex.neg_re]

namespace Tiling
namespace HalfPlane
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

/-- The real part of a multiple of the corner is a height. -/
theorem height_eq (ν : ℂ) (z : ℤ × ℤ) : H.height ν.re (ν * ω).re z = (ν * H.corner z).re := by
  unfold height corner
  generalize (H.pos z.1 z.2).pt = v
  obtain ⟨a, b⟩ := v
  rw [emb_mk, show ν * ((a : ℂ) + b * ω) = ν * a + ν * ω * b by ring, Complex.add_re,
    Complex.re_mul_ofReal, Complex.re_mul_ofReal]

variable {H} in
theorem Kills.succ {k s d₁ : ℕ} (zero : H.Kills k (s + 1) d₁) : H.Kills (k + 1) s (d₁ + 2) := by
  intro x y hy hx
  push_cast at hy
  have hx' : ∀ x' : ℤ, x ≤ x' → x' ≤ x + 2 → |x'| ≤ ((s + 1 : ℕ) : ℤ) * H.depth y := by
    intro x' h₁ h₂
    rw [abs_le] at hx ⊢
    push_cast
    exact ⟨by linarith, by linarith⟩
  rw [Function.iterate_succ_apply', S, zero x y (by omega) (hx' x le_rfl (by omega)),
    zero (x + 1) y (by omega) (hx' _ (by omega) (by omega)),
    zero (x + 2) y (by omega) (hx' _ (by omega) le_rfl), add_zero, add_zero]

variable {H} in
/-- **A power of `1 + E + E²` from the fourth one on kills the rows of a sector only if the power
before it does.** -/
theorem Class.false_of_ne_zero {m s d₁ : ℕ} {β : ℤ → ℤ} (hm : 3 ≤ m) (hs : 2 ≤ s) (hd : 1 ≤ d₁)
    (cls : H.Class m s d₁ β) {c₀ : ℤ} (hβ : β c₀ ≠ 0) : False := by
  obtain ⟨κ, κ₀, top⟩ := cls.exists_top_corner hs hd hβ
  obtain ⟨p₁, r₁, p₂, r₂, p₃, r₃, p₄, r₄, hp₁, hp₃, c₁₂, c₂₃, c₃₄, c₁₃, s₁, s₂, s₃, s₄⟩ :=
    exists_directions (n := m + 1) (by omega)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = p₁ + r₁ + p₃ + r₃ := ⟨_, rfl⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℤ, d₀ = d₁ + m + 100 * N + 100 := ⟨_, rfl⟩
  -- along a ray the height is a polynomial
  have ray : ∀ (q : ℤ × ℤ) (p r : ℕ), d₁ ≤ H.depth q.2 → |q.1| + 2 * m + 2 ≤ s * H.depth q.2 →
      Poly (m + 1) (-(((p : ℂ) + r * ρ) ^ (m + 1)).re) fun t =>
        H.height (-κ⁻¹).re (-κ⁻¹ * ω).re (H.cone q (t * p) (t * r)) := by
    intro q p r h₁ h₂
    have e : (Complex.reAddGroupHom.comp (AddMonoidHom.mulLeft (-κ⁻¹)))
        (((step p r)^[m + 1] fun j => κ * ρ ^ j) 0) = -(((p : ℂ) + r * ρ) ^ (m + 1)).re := by
      rw [iterate_step_geom]
      exact re_neg_inv_mul κ₀ _
    rw [← e]
    exact (((top q h₁ h₂).poly p r).map _).congr fun t => (H.height_eq _ _).symm
  -- the apexes of the rays lie in the sector
  have good : ∀ q : ℤ × ℤ, 2 * d₀ - 27 ≤ H.cA q → d₀ - 54 * (N : ℤ) ≤ H.cB q →
      (d₁ : ℤ) ≤ H.depth q.2 ∧ |q.1| + 2 * m + 2 ≤ s * H.depth q.2 := by
    intro q hA hB
    have e := H.three_mul_depth q
    have hx : |q.1| ≤ 2 * H.depth q.2 - (2 * m + 2) := by
      unfold cA depth at hA
      unfold cB depth at hB
      unfold depth
      rw [abs_le]
      split_ifs at hA hB ⊢ <;> exact ⟨by omega, by omega⟩
    have ss := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ s by exact_mod_cast hs)
      (show 0 ≤ H.depth q.2 by omega)
    exact ⟨by omega, by linarith⟩
  have good₀ : (d₁ : ℤ) ≤ H.depth (0, H.depth d₀).2 ∧
      |(0, H.depth d₀).1| + 2 * m + 2 ≤ s * H.depth (0, H.depth d₀).2 := by
    show (d₁ : ℤ) ≤ H.depth (H.depth d₀) ∧ |(0 : ℤ)| + 2 * m + 2 ≤ s * H.depth (H.depth d₀)
    rw [H.depth_depth, abs_zero]
    have ss := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ s by exact_mod_cast hs)
      (show 0 ≤ d₀ by omega)
    exact ⟨by omega, by linarith⟩
  refine H.false_of_heights (-κ⁻¹).re (-κ⁻¹ * ω).re (d₀ := d₀) (by omega) hp₁ hp₃ c₁₂ c₂₃ c₃₄ c₁₃
    (fun q hA hB => ?_) (fun q hA hB => ?_) (fun K => ?_) (fun K => ?_)
  · rw [← hN] at hB
    exact (ray q p₁ r₁ (good q hA hB).1 (good q hA hB).2).exists_le (neg_neg_of_pos s₁)
  · rw [← hN] at hB
    exact (ray q p₃ r₃ (good q hA hB).1 (good q hA hB).2).exists_le (neg_neg_of_pos s₃)
  · exact (ray _ p₂ r₂ good₀.1 good₀.2).exists_forall_le (neg_pos.2 s₂) K
  · exact (ray _ p₄ r₄ good₀.1 good₀.2).exists_forall_le (neg_pos.2 s₄) K

/-- **A tiling in which every side is used at most `M` times contains no half-plane.** -/
theorem false_of_bound (H : T.HalfPlane) {M : ℕ}
    (bound : ∀ n, {i | T.side i = n}.Finite ∧ {i | T.side i = n}.ncard ≤ M) : False := by
  have all : ∀ k d₁ : ℕ, H.Kills k 4 d₁ → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d₁ zero
      match k, ih, zero with
      | 0, _, zero =>
        exact (Kills.succ (s := 2) (Kills.succ (s := 3) zero)).false_of_two le_rfl bound
      | 1, _, zero => exact (Kills.succ (s := 3) zero).false_of_two (by norm_num) bound
      | 2, _, zero => exact zero.false_of_two (by norm_num) bound
      | 3, _, zero => exact zero.false_of_three (by norm_num) bound
      | m + 4, ih, zero =>
        obtain ⟨β, cls⟩ := (zero.mono (Nat.le_add_right d₁ 2)).exists_class (m := m + 3)
          (by norm_num) (Nat.le_add_left 2 d₁)
        by_cases hβ : ∀ c, β c = 0
        · exact ih (m + 3) (Nat.lt_succ_self _) (d₁ + 2) fun x y hy hx => by
            rw [cls.2.2 x y hy hx, hβ]
        · obtain ⟨c₀, hc₀⟩ := not_forall.1 hβ
          exact cls.false_of_ne_zero (by omega) (by norm_num) (by omega) hc₀
  obtain ⟨k, d₁, zero⟩ := H.exists_iterate_S_val_eq_zero 4
  exact all k d₁ zero

end HalfPlane
end Tiling
end Repeats
