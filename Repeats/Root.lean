module

public import Triangles.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A third root of unity

The unit vectors on the three lines of the triangles differ by the factor `ρ = ω - 1`, a third root
of unity.
-/

@[expose] public section

namespace Repeats
open Triangles

theorem ω_sq : ω ^ 2 = ω - 1 := by
  rw [sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, ω]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, ω]
    ring

/-- The third root of unity `ω - 1`. -/
noncomputable def ρ : ℂ := ω - 1

theorem ρ_sq : ρ ^ 2 = -ρ - 1 := by
  unfold ρ
  linear_combination ω_sq

theorem ρ_cube : ρ ^ 3 = 1 := by
  linear_combination (ρ - 1) * ρ_sq

theorem ρ_re : ρ.re = -1 / 2 := by
  simp only [ρ, Complex.sub_re, Complex.one_re, ω]
  norm_num

theorem ρ_im : ρ.im = √3 / 2 := by
  simp only [ρ, Complex.sub_im, Complex.one_im, ω, sub_zero]

end Repeats
