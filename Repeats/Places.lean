module

public import Repeats.Half
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The half-plane: lines and corners

How the line of the side and the corner of a flag change from a place of the half-plane to the
next one in its row and in its column. The corners of the triangle at `(x, y)` are the corners of
the flags at `(x, y)`, `(x - 1, y + 1)` and `(x - 1, y)`. Neighbours in a row and in a column touch.
-/

@[expose] public section

namespace Repeats
namespace Tiling
open Flags
variable {ι : Type*} {T : Tiling ι} {F : T.Flags}

/-- The unit vectors on the three lines have integer coordinates. -/
theorem w_eq (l : ZMod 3) : w l =
    (((![1, 0, -1] : ZMod 3 → ℤ) l : ℝ), ((![0, -1, 1] : ZMod 3 → ℤ) l : ℝ)) := by
  simp only [w]
  fin_cases l <;> ext <;> simp

/-- The unit vectors on the three lines have sum zero. -/
theorem w_sum (l : ZMod 3) : w l + w (l + 1) + w (l + 2) = 0 := by
  have hi : ∀ l m n : ZMod 3, m = l + 1 → n = l + 2 →
      (![1, 0, -1] : ZMod 3 → ℤ) l + (![1, 0, -1] : ZMod 3 → ℤ) m +
        (![1, 0, -1] : ZMod 3 → ℤ) n = 0 ∧
      (![0, -1, 1] : ZMod 3 → ℤ) l + (![0, -1, 1] : ZMod 3 → ℤ) m +
        (![0, -1, 1] : ZMod 3 → ℤ) n = 0 := by decide +kernel
  rw [w_eq, w_eq, w_eq]
  ext
  · simp only [Prod.fst_add, Prod.fst_zero]
    exact_mod_cast (hi l _ _ rfl rfl).1
  · simp only [Prod.snd_add, Prod.snd_zero]
    exact_mod_cast (hi l _ _ rfl rfl).2

theorem line_P (F : T.Flags) : (T.P F).line = F.line + 1 := by
  rw [P_apply, line_s, line_t]
  exact (by decide +kernel : ∀ l : ZMod 3, l + 2 + 2 = l + 1) _

theorem pt_P (F : T.Flags) : (T.P F).pt = F.pt + ((T.P F).a : ℝ) • w (F.line + 2) := by
  rw [P_apply, pt_s, pt_t, line_t, a_s]

theorem pt_Q (h : T.Clean F) : (T.Q F).pt = F.pt - ((T.P F).a : ℝ) • w F.line := by
  have h₁ := congrArg Prod.fst (w_sum F.line)
  have h₂ := congrArg Prod.snd (w_sum F.line)
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  rw [Q_apply h, pt_t, show T.r F = T.s (T.s (T.t F)) from rfl, pt_s, pt_s, pt_t, line_s, line_t,
    a_s, P_apply, a_s, (by decide +kernel : ∀ l : ZMod 3, l + 2 + 2 = l + 1) F.line]
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    linear_combination ((T.t F).a : ℝ) * h₁
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    linear_combination ((T.t F).a : ℝ) * h₂

/-- A height of a point of a triangle is at most the largest height of its corners. -/
theorem height_le_of_mem {p : ℝ × ℝ} (h : T.Mem F.tile p) (α β : ℝ) {c : ℝ}
    (h₀ : α * F.pt.1 + β * F.pt.2 ≤ c) (h₁ : α * (T.s F).pt.1 + β * (T.s F).pt.2 ≤ c)
    (h₂ : α * (T.s (T.s F)).pt.1 + β * (T.s (T.s F)).pt.2 ≤ c) : α * p.1 + β * p.2 ≤ c := by
  obtain ⟨a, b, d, ha, hb, hd, sum, e⟩ := F.flag.covers.1 h
  have e : p = F.pt + a • u F.dir + b • u (F.dir + 1) := e
  have e₁ : (T.s F).pt = F.pt + (T.side F.tile : ℝ) • u F.dir := rfl
  have e₂ : (T.s (T.s F)).pt = (T.s F).pt + (T.side (T.s F).tile : ℝ) • u (T.s F).dir := rfl
  have e₃ : u (F.dir + 2 * 1) = u (F.dir + 1) - u F.dir := u_two F.dir true
  rw [tile_s, dir_s] at e₂
  rw [mul_one] at e₃
  have key : (T.side F.tile : ℝ) * (α * p.1 + β * p.2) = d * (α * F.pt.1 + β * F.pt.2) +
      a * (α * (T.s F).pt.1 + β * (T.s F).pt.2) +
      b * (α * (T.s (T.s F)).pt.1 + β * (T.s (T.s F)).pt.2) := by
    rw [e, e₂, e₁, e₃, ← sum]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have le : (T.side F.tile : ℝ) * (α * p.1 + β * p.2) ≤ T.side F.tile * c := by
    rw [key, ← sum]
    linarith [mul_le_mul_of_nonneg_left h₀ hd, mul_le_mul_of_nonneg_left h₁ ha,
      mul_le_mul_of_nonneg_left h₂ hb]
  exact le_of_mul_le_mul_left le (by linarith [T.side_pos F.tile])

namespace HalfPlane
variable (H : T.HalfPlane)

theorem line_right (x y : ℤ) : (H.pos (x + 1) y).line = (H.pos x y).line + 1 := by
  rw [← P_pos, line_P]

theorem line_up {y : ℤ} (hy : 1 ≤ H.depth y) (x : ℤ) :
    (H.pos x (y + 1)).line = (H.pos x y).line + 2 := by
  rw [← H.Q_pos hy, line_Q (H.clean_pos x y)]

/-- The corner of the next flag in the row. -/
theorem pt_right (x y : ℤ) : (H.pos (x + 1) y).pt =
    (H.pos x y).pt + ((H.pos (x + 1) y).a : ℝ) • w ((H.pos x y).line + 2) := by
  rw [← P_pos, pt_P]

/-- The corner of the next flag in the column. -/
theorem pt_up {y : ℤ} (hy : 1 ≤ H.depth y) (x : ℤ) : (H.pos x (y + 1)).pt =
    (H.pos x y).pt - ((H.pos (x + 1) y).a : ℝ) • w (H.pos x y).line := by
  rw [← H.Q_pos hy, pt_Q (H.clean_pos x y), P_pos]

/-- The second corner of the triangle at `(x, y)` is the corner of the flag at `(x - 1, y + 1)`. -/
theorem pt_s_pos {y : ℤ} (hy : 1 ≤ H.depth y) (x : ℤ) :
    (T.s (H.pos x y)).pt = (H.pos (x - 1) (y + 1)).pt := by
  rw [← pt_t (T.s (H.pos x y)), t_s (H.clean_pos x y), H.Q_pos hy, H.P_inv_pos]

/-- The third corner of the triangle at `(x, y)` is the corner of the flag at `(x - 1, y)`. -/
theorem pt_s_inv_pos {y : ℤ} (hy : 1 ≤ H.depth (y - 1)) (x : ℤ) :
    (T.s⁻¹ (H.pos x y)).pt = (H.pos (x - 1) y).pt := by
  rw [← pt_t (T.s⁻¹ (H.pos x y)), t_s_inv, H.Q_inv_pos hy, ← pt_t (T.s (H.pos x (y - 1))),
    t_s (H.clean_pos _ _), H.Q_pos hy, sub_add_cancel, H.P_inv_pos]

/-- Neighbours in a row touch: the next triangle contains the corner of the flag. -/
theorem mem_pt_right (x y : ℤ) : T.Mem (H.pos (x + 1) y).tile (H.pos x y).pt := by
  have h := mem_pt (T.t (H.pos x y))
  rwa [pt_t, ← tile_s, ← P_apply, H.P_pos] at h

/-- Neighbours in a column touch, in the second corner of the lower triangle. -/
theorem mem_pt_up {y : ℤ} (hy : 1 ≤ H.depth y) (x : ℤ) :
    T.Mem (H.pos x y).tile (H.pos (x - 1) (y + 1)).pt := by
  have h := mem_pt (T.s (H.pos x y))
  rwa [tile_s, H.pt_s_pos hy] at h

end HalfPlane
end Tiling
end Repeats
