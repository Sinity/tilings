module

public import Repeats.Adjacent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The diameter of a triangle

The size of a vector is the larger of the absolute values of its two coordinates. Two points of a
triangle of side `n` differ by a vector of size at most `n`.
-/

@[expose] public section

namespace Repeats

/-- The size of a vector: the larger of the absolute values of its coordinates. -/
noncomputable def size (v : ℝ × ℝ) : ℝ := max |v.1| |v.2|

theorem size_nonneg (v : ℝ × ℝ) : 0 ≤ size v := (abs_nonneg _).trans (le_max_left _ _)

theorem size_sub_comm (v w : ℝ × ℝ) : size (v - w) = size (w - v) := by
  unfold size
  rw [Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub, abs_sub_comm v.1, abs_sub_comm v.2]

theorem size_sub_le {F : Frame} {n : ℝ} {p q : ℝ × ℝ} (hp : Covers F n p) (hq : Covers F n q) :
    size (p - q) ≤ n := by
  obtain ⟨a, b, c, ha, hb, hc, sum, rfl⟩ := hp
  obtain ⟨a', b', c', ha', hb', hc', sum', rfl⟩ := hq
  have key : ∀ (d : ZMod 6) (s : Bool),
      ((ux d).natAbs ≤ 1 ∧ (ux (d + sg s)).natAbs ≤ 1 ∧
        (ux d = ux (d + sg s) ∨ ux d = 0 ∨ ux (d + sg s) = 0)) ∧
      ((uy d).natAbs ≤ 1 ∧ (uy (d + sg s)).natAbs ≤ 1 ∧
        (uy d = uy (d + sg s) ∨ uy d = 0 ∨ uy (d + sg s) = 0)) := by decide +kernel
  have small : ∀ (α : ℤ) (t : ℝ), α.natAbs ≤ 1 → |(α : ℝ) * t| ≤ |t| := fun α t h => by
    rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have le : ((α.natAbs : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.2 le) (abs_nonneg t)]
  have comb : ∀ (α β : ℤ) (x y : ℝ), α.natAbs ≤ 1 → β.natAbs ≤ 1 → (α = β ∨ α = 0 ∨ β = 0) →
      |x| ≤ n → |y| ≤ n → |x + y| ≤ n → |(α : ℝ) * x + (β : ℝ) * y| ≤ n := by
    rintro α β x y hα hβ (rfl | rfl | rfl) hx hy hxy
    · rw [← mul_add]
      exact (small α _ hα).trans hxy
    · simpa using (small β y hβ).trans hy
    · simpa using (small α x hα).trans hx
  have hx : |a - a'| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
  have hy : |b - b'| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
  have hxy : |a - a' + (b - b')| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
  refine max_le ?_ ?_
  · have e : (F.v + a • u F.d + b • u (F.d + sg F.c) -
        (F.v + a' • u F.d + b' • u (F.d + sg F.c))).1 =
        (ux F.d : ℝ) * (a - a') + (ux (F.d + sg F.c) : ℝ) * (b - b') := by
      simp only [u, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      ring
    rw [e]
    exact comb _ _ _ _ (key F.d F.c).1.1 (key F.d F.c).1.2.1 (key F.d F.c).1.2.2 hx hy hxy
  · have e : (F.v + a • u F.d + b • u (F.d + sg F.c) -
        (F.v + a' • u F.d + b' • u (F.d + sg F.c))).2 =
        (uy F.d : ℝ) * (a - a') + (uy (F.d + sg F.c) : ℝ) * (b - b') := by
      simp only [u, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    exact comb _ _ _ _ (key F.d F.c).2.1 (key F.d F.c).2.2.1 (key F.d F.c).2.2.2 hx hy hxy

theorem size_add_le (v w : ℝ × ℝ) : size (v + w) ≤ size v + size w := by
  unfold size
  rw [Prod.fst_add, Prod.snd_add]
  exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

namespace Tiling
variable {ι : Type*} {T : Tiling ι} {i : ι} {p q : ℝ × ℝ}

/-- **A triangle of side `n` has diameter at most `n`.** -/
theorem size_sub_le_side (hp : T.Mem i p) (hq : T.Mem i q) : size (p - q) ≤ T.side i :=
  size_sub_le hp hq

/-- So the distances of two of its points from a third point differ by at most `n`. -/
theorem size_sub_le_add (hp : T.Mem i p) (hq : T.Mem i q) (c : ℝ × ℝ) :
    size (q - c) ≤ size (p - c) + T.side i := by
  have h := size_add_le (p - c) (q - p)
  rw [sub_add_sub_cancel'] at h
  linarith [size_sub_le_side hq hp]

end Tiling

end Repeats
