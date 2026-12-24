module

public import Repeats.Root
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four directions on which a power changes its sign

The numbers `p + r ρ` with `p, r ≥ 0` fill a sector of 120°. A power `n ≥ 4` of them turns by more
than 360° there. So there are four directions with integer coordinates, in the order of their
angles, on which the real part of the power is positive, negative, positive and negative
(`exists_directions`).
-/

@[expose] public section

namespace Repeats
open Real

/-- The real part of the power `n` of `1 + t ρ`. -/
noncomputable def rePow (n : ℕ) (t : ℝ) : ℝ := ((1 + (t : ℂ) * ρ) ^ n).re

theorem continuous_rePow (n : ℕ) : Continuous (rePow n) :=
  show Continuous fun t : ℝ => ((1 + (t : ℂ) * ρ) ^ n).re from
    Complex.continuous_re.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow n)

/-- On the ray at the angle `θ` the power is a positive multiple of `exp (n θ i)`. -/
private theorem rePow_ray {θ : ℝ} (h : 0 < sin (θ + π / 3)) (n : ℕ) :
    rePow n (sin θ / sin (θ + π / 3)) = (√3 / 2 / sin (θ + π / 3)) ^ n * cos (n * θ) := by
  have hS : sin (θ + π / 3) = sin θ * (1 / 2) + cos θ * (√3 / 2) := by
    rw [sin_add, cos_pi_div_three, sin_pi_div_three]
  have hc : ((sin (θ + π / 3) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
  have key : ((sin (θ + π / 3) : ℝ) : ℂ) + ((sin θ : ℝ) : ℂ) * ρ =
      ((√3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, ρ_re, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, hS]
      ring
    · rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, ρ_im, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
      ring
  have e : 1 + ((sin θ / sin (θ + π / 3) : ℝ) : ℂ) * ρ =
      ((√3 / 2 / sin (θ + π / 3) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
    calc 1 + ((sin θ / sin (θ + π / 3) : ℝ) : ℂ) * ρ
        = (((sin (θ + π / 3) : ℝ) : ℂ) + ((sin θ : ℝ) : ℂ) * ρ) /
            ((sin (θ + π / 3) : ℝ) : ℂ) := by
          rw [Complex.ofReal_div, add_div, div_self hc, div_mul_eq_mul_div]
      _ = _ := by
          rw [key, Complex.ofReal_div (√3 / 2) (sin (θ + π / 3))]
          ring
  rw [rePow, e, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← Complex.exp_natCast_mul,
    show (n : ℂ) * (θ * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- The rays turn with the angle. -/
private theorem ray_lt {θ θ' : ℝ} (h₀ : 0 < θ) (h : θ < θ') (h' : θ' + π / 3 < π) :
    sin θ / sin (θ + π / 3) < sin θ' / sin (θ' + π / 3) := by
  have S := sin_pos_of_pos_of_lt_pi (x := θ + π / 3) (by linarith [pi_pos]) (by linarith)
  have S' := sin_pos_of_pos_of_lt_pi (x := θ' + π / 3) (by linarith [pi_pos]) h'
  have d := sin_pos_of_pos_of_lt_pi (x := θ' - θ) (by linarith) (by linarith [pi_pos])
  rw [sin_sub] at d
  rw [div_lt_div_iff₀ S S', sin_add, sin_add, cos_pi_div_three, sin_pi_div_three]
  nlinarith [mul_pos d (Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num))]

theorem re_pow_eq (n : ℕ) {p : ℕ} (hp : 0 < p) (r : ℕ) :
    (((p : ℂ) + r * ρ) ^ n).re = (p : ℝ) ^ n * rePow n ((r : ℝ) / p) := by
  have hc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have e : (p : ℂ) + r * ρ = ((p : ℝ) : ℂ) * (1 + (((r : ℝ) / p : ℝ) : ℂ) * ρ) := by
    push_cast
    field_simp
  rw [e, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, rePow]

/-- A rational number near `t` at which a continuous function is still positive. -/
theorem exists_ratio {f : ℝ → ℝ} (hf : Continuous f) {l t u : ℝ} (hl : 0 ≤ l) (h₁ : l < t)
    (h₂ : t < u) (h : 0 < f t) :
    ∃ p r : ℕ, 0 < p ∧ l < (r : ℝ) / p ∧ (r : ℝ) / p < u ∧ 0 < f ((r : ℝ) / p) := by
  obtain ⟨q, ⟨q₁, q₂⟩, q₃⟩ := Rat.denseRange_cast.exists_mem_open
    (isOpen_Ioo.inter (isOpen_Ioi.preimage hf))
    (⟨t, ⟨h₁, h₂⟩, h⟩ : (Set.Ioo l u ∩ f ⁻¹' Set.Ioi 0).Nonempty)
  have qpos : 0 < q := by exact_mod_cast hl.trans_lt q₁
  have hn : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 qpos).le
  have e : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast hn.symm
  exact ⟨q.den, q.num.toNat, Nat.pos_of_ne_zero q.den_nz, by rw [← e]; exact q₁,
    by rw [← e]; exact q₂, by rw [← e]; exact q₃⟩

theorem mul_lt_mul_of_div_lt_div {p r p' r' : ℕ} (hp : 0 < p) (hp' : 0 < p')
    (h : (r : ℝ) / p < (r' : ℝ) / p') : r * p' < p * r' := by
  rw [div_lt_div_iff₀ (Nat.cast_pos.2 hp) (Nat.cast_pos.2 hp')] at h
  have h' : r * p' < r' * p := by exact_mod_cast h
  rwa [Nat.mul_comm r' p] at h'

/-- **Four directions in the sector on which the power `n ≥ 4` changes its sign.** -/
theorem exists_directions {n : ℕ} (hn : 4 ≤ n) : ∃ p₁ r₁ p₂ r₂ p₃ r₃ p₄ r₄ : ℕ,
    0 < p₁ ∧ 0 < p₃ ∧ r₁ * p₂ ≤ p₁ * r₂ ∧ r₂ * p₃ ≤ p₂ * r₃ ∧ r₃ * p₄ < p₃ * r₄ ∧
    r₁ * p₃ < p₁ * r₃ ∧ 0 < (((p₁ : ℂ) + r₁ * ρ) ^ n).re ∧ (((p₂ : ℂ) + r₂ * ρ) ^ n).re < 0 ∧
    0 < (((p₃ : ℂ) + r₃ * ρ) ^ n).re ∧ (((p₄ : ℂ) + r₄ * ρ) ^ n).re < 0 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = π / n := ⟨_, rfl⟩
  have n₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n₄ : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have nu : (n : ℝ) * u = π := by
    rw [hu]
    field_simp
  have u₀ : 0 < u := by
    rw [hu]
    exact div_pos pi_pos n₀
  have u₄ : 4 * u ≤ π := by
    rw [← nu]
    exact mul_le_mul_of_nonneg_right n₄ u₀.le
  have S : ∀ θ : ℝ, 0 < θ → θ ≤ 13 * u / 5 → 0 < sin (θ + π / 3) := fun θ h₁ h₂ =>
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, ∀ θ, t θ = sin θ / sin (θ + π / 3) := ⟨_, fun _ => rfl⟩
  have val : ∀ θ : ℝ, 0 < θ → θ ≤ 13 * u / 5 →
      ∃ c : ℝ, 0 < c ∧ rePow n (t θ) = c * cos (n * θ) := fun θ h₁ h₂ =>
    ⟨_, pow_pos (div_pos (div_pos (Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)) two_pos)
      (S θ h₁ h₂)) n, by
      rw [ht]
      exact rePow_ray (S θ h₁ h₂) n⟩
  have lt : ∀ θ θ' : ℝ, 0 < θ → θ < θ' → θ' ≤ 13 * u / 5 → t θ < t θ' := fun θ θ' h₁ h₂ h₃ => by
    rw [ht, ht]
    exact ray_lt h₁ h₂ (by linarith [pi_pos])
  -- at the angles `u / 4`, `u`, `2 u`, `13 u / 5` the power is at `π / 4`, `π`, `2 π`, `13 π / 5`
  obtain ⟨c₁, hc₁, v₁⟩ := val (u / 4) (by linarith) (by linarith)
  obtain ⟨c₂, hc₂, v₂⟩ := val u u₀ (by linarith)
  obtain ⟨c₃, hc₃, v₃⟩ := val (2 * u) (by linarith) (by linarith)
  obtain ⟨c₄, hc₄, v₄⟩ := val (13 * u / 5) (by linarith) le_rfl
  rw [show (n : ℝ) * (u / 4) = n * u / 4 by ring, nu] at v₁
  rw [nu, cos_pi] at v₂
  rw [show (n : ℝ) * (2 * u) = 2 * (n * u) by ring, nu, cos_two_pi] at v₃
  rw [show (n : ℝ) * (13 * u / 5) = 13 * (n * u) / 5 by ring, nu] at v₄
  have k₁ : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have k₄ : cos (13 * π / 5) < 0 := by
    rw [← cos_sub_two_pi]
    exact cos_neg_of_pi_div_two_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  have s₁ : 0 < rePow n (t (u / 4)) := by
    rw [v₁]
    exact mul_pos hc₁ k₁
  have s₂ : 0 < -rePow n (t u) := by
    rw [v₂]
    linarith
  have s₃ : 0 < rePow n (t (2 * u)) := by
    rw [v₃]
    linarith
  have s₄ : 0 < -rePow n (t (13 * u / 5)) := by
    rw [v₄]
    exact neg_pos.2 (mul_neg_of_pos_of_neg hc₄ k₄)
  have t₀ : 0 < t (u / 4) := by
    rw [ht]
    exact div_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))
      (S _ (by linarith) (by linarith))
  have l₁ := lt (u / 4) u (by linarith) (by linarith) (by linarith)
  have l₂ := lt u (2 * u) u₀ (by linarith) (by linarith)
  have l₃ := lt (2 * u) (13 * u / 5) (by linarith) (by linarith) le_rfl
  obtain ⟨p₁, r₁, hp₁, -, b₁, g₁⟩ := exists_ratio (continuous_rePow n) le_rfl t₀
    (show t (u / 4) < (t (u / 4) + t u) / 2 by linarith) s₁
  obtain ⟨p₂, r₂, hp₂, a₂, b₂, g₂⟩ := exists_ratio (continuous_rePow n).neg (by linarith)
    (show (t (u / 4) + t u) / 2 < t u by linarith)
    (show t u < (t u + t (2 * u)) / 2 by linarith) s₂
  obtain ⟨p₃, r₃, hp₃, a₃, b₃, g₃⟩ := exists_ratio (continuous_rePow n) (by linarith)
    (show (t u + t (2 * u)) / 2 < t (2 * u) by linarith)
    (show t (2 * u) < (t (2 * u) + t (13 * u / 5)) / 2 by linarith) s₃
  obtain ⟨p₄, r₄, hp₄, a₄, -, g₄⟩ := exists_ratio (continuous_rePow n).neg (by linarith)
    (show (t (2 * u) + t (13 * u / 5)) / 2 < t (13 * u / 5) by linarith) (lt_add_one _) s₄
  refine ⟨p₁, r₁, p₂, r₂, p₃, r₃, p₄, r₄, hp₁, hp₃,
    (mul_lt_mul_of_div_lt_div hp₁ hp₂ (b₁.trans a₂)).le,
    (mul_lt_mul_of_div_lt_div hp₂ hp₃ (b₂.trans a₃)).le,
    mul_lt_mul_of_div_lt_div hp₃ hp₄ (b₃.trans a₄),
    mul_lt_mul_of_div_lt_div hp₁ hp₃ (b₁.trans (a₂.trans (b₂.trans a₃))), ?_, ?_, ?_, ?_⟩
  · rw [re_pow_eq n hp₁]
    exact mul_pos (pow_pos (Nat.cast_pos.2 hp₁) n) g₁
  · rw [re_pow_eq n hp₂]
    exact mul_neg_of_pos_of_neg (pow_pos (Nat.cast_pos.2 hp₂) n) (neg_pos.1 g₂)
  · rw [re_pow_eq n hp₃]
    exact mul_pos (pow_pos (Nat.cast_pos.2 hp₃) n) g₃
  · rw [re_pow_eq n hp₄]
    exact mul_neg_of_pos_of_neg (pow_pos (Nat.cast_pos.2 hp₄) n) (neg_pos.1 g₄)

end Repeats
