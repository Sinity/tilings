module

public import Repeats.Places
public import Repeats.Maximum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The half-plane: the corners are harmonic

The corner of the flag at a place of the half-plane is the mean of the corners at the three places
`(x - 1, y - 1)`, `(x + 2, y - 1)`, `(x - 1, y + 2)`. These are the steps of the walk for which the
signed sides are harmonic. So a height of the corners over a finite set of places is at most its
maximum over the places around it (`height_le`), and so are the heights of all points of the
triangles at these places (`height_le_of_mem_tile`).
-/

@[expose] public section

namespace Repeats
namespace Tiling
namespace HalfPlane
open Flags
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

/-- The identity of vectors behind `pt_harm`. -/
theorem harm_aux {P A B C : ℝ × ℝ} (h : A + B + C = 0) {a₁ a₂ a₃ a₄ a₅ a₆ : ℝ}
    (r₁ : a₁ + a₂ + a₄ = 0) (r₂ : a₄ + a₅ + a₆ = 0) (r₃ : a₂ + a₃ + a₅ = 0) :
    P + (P + a₁ • C + a₂ • A + a₃ • B) + (P - a₁ • A - a₄ • C - a₆ • B) =
      (3 : ℝ) • (P - a₁ • A + a₄ • B) := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    linear_combination (a₁ - a₄) * h₁ + A.1 * r₁ + B.1 * (r₃ - r₂ - r₁)
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    linear_combination (a₁ - a₄) * h₂ + A.2 * r₁ + B.2 * (r₃ - r₂ - r₁)

/-- **The corners are harmonic.** -/
theorem pt_harm {y : ℤ} (hy : 1 ≤ H.depth (y - 1)) (hy' : 1 ≤ H.depth y)
    (hy'' : 1 ≤ H.depth (y + 1)) (x : ℤ) :
    (H.pos (x - 1) (y - 1)).pt + (H.pos (x + 2) (y - 1)).pt + (H.pos (x - 1) (y + 2)).pt =
      (3 : ℝ) • (H.pos x y).pt := by
  have z := (by decide +kernel : ∀ l : ZMod 3, l + 1 + 2 = l ∧ l + 1 + 1 + 2 = l + 1 ∧
    l + 2 + 2 = l + 1) (H.pos (x - 1) (y - 1)).line
  -- the row below
  have e₁ := H.pt_right (x - 1) (y - 1)
  have e₂ := H.pt_right x (y - 1)
  have e₃ := H.pt_right (x + 1) (y - 1)
  have l₁ := H.line_right (x - 1) (y - 1)
  have l₂ := H.line_right x (y - 1)
  rw [sub_add_cancel] at e₁ l₁
  rw [l₁] at e₂ l₂
  rw [l₂] at e₃
  -- the column on the left
  have e₄ := H.pt_up hy (x - 1)
  have l₃ := H.line_up hy (x - 1)
  rw [sub_add_cancel, sub_add_cancel] at e₄
  rw [sub_add_cancel] at l₃
  have e₅ := H.pt_right (x - 1) y
  have e₆ := H.pt_up hy' (x - 1)
  have l₄ := H.line_up hy' (x - 1)
  have e₇ := H.pt_up hy'' (x - 1)
  rw [sub_add_cancel, l₃] at e₅ e₆
  rw [l₃] at l₄
  rw [sub_add_cancel, l₄] at e₇
  -- the sides
  have r₁ := a_sum (H.clean_pos x (y - 1))
  have r₂ := a_sum (H.clean_pos x y)
  have r₃ := a_sum (H.clean_pos (x + 1) (y - 1))
  rw [H.P_pos, H.Q_pos hy, sub_add_cancel] at r₁ r₃
  rw [H.P_pos, H.Q_pos hy'] at r₂
  rw [show x + 2 = x + 1 + 1 by ring, show y + 2 = y + 1 + 1 by ring, e₃, e₂, e₁, e₇, e₆, e₅, e₄,
    z.2.1, z.1, z.2.2]
  exact harm_aux (a₅ := ((H.pos (x + 1) y).a : ℝ)) (w_sum _) (by exact_mod_cast r₁)
    (by exact_mod_cast r₂) (by exact_mod_cast r₃)

/-- **The maximum principle for the corners**: a height `α x + β y` of the corners over a finite
set `D` of places is at most its maximum over the places around `D`. -/
theorem height_le {D D' : Finset (ℤ × ℤ)}
    (nb : ∀ q ∈ D, (q.1 - 1, q.2 - 1) ∈ D' ∧ (q.1 + 2, q.2 - 1) ∈ D' ∧ (q.1 - 1, q.2 + 2) ∈ D')
    (deep : ∀ q ∈ D, 1 ≤ H.depth (q.2 - 1) ∧ 1 ≤ H.depth q.2 ∧ 1 ≤ H.depth (q.2 + 1))
    (α β : ℝ) {c : ℝ}
    (bound : ∀ q ∈ D', q ∉ D → α * (H.pos q.1 q.2).pt.1 + β * (H.pos q.1 q.2).pt.2 ≤ c) :
    ∀ q ∈ D', α * (H.pos q.1 q.2).pt.1 + β * (H.pos q.1 q.2).pt.2 ≤ c := by
  refine le_of_harm (f := fun x y => α * (H.pos x y).pt.1 + β * (H.pos x y).pt.2) nb
    (fun q hq => ?_) bound
  have e := H.pt_harm (deep q hq).1 (deep q hq).2.1 (deep q hq).2.2 q.1
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
  show α * (H.pos (q.1 - 1) (q.2 - 1)).pt.1 + β * (H.pos (q.1 - 1) (q.2 - 1)).pt.2 +
      (α * (H.pos (q.1 + 2) (q.2 - 1)).pt.1 + β * (H.pos (q.1 + 2) (q.2 - 1)).pt.2) +
      (α * (H.pos (q.1 - 1) (q.2 + 2)).pt.1 + β * (H.pos (q.1 - 1) (q.2 + 2)).pt.2) =
    3 * (α * (H.pos q.1 q.2).pt.1 + β * (H.pos q.1 q.2).pt.2)
  linear_combination α * e₁ + β * e₂

/-- **The triangles at these places lie in every half-plane that contains the corners at the
places around `D`.** -/
theorem height_le_of_mem_tile {D D' : Finset (ℤ × ℤ)} {x y : ℤ}
    (nb : ∀ q ∈ D, (q.1 - 1, q.2 - 1) ∈ D' ∧ (q.1 + 2, q.2 - 1) ∈ D' ∧ (q.1 - 1, q.2 + 2) ∈ D')
    (deep : ∀ q ∈ D, 1 ≤ H.depth (q.2 - 1) ∧ 1 ≤ H.depth q.2 ∧ 1 ≤ H.depth (q.2 + 1))
    (α β : ℝ) {c : ℝ}
    (bound : ∀ q ∈ D', q ∉ D → α * (H.pos q.1 q.2).pt.1 + β * (H.pos q.1 q.2).pt.2 ≤ c)
    (h₀ : (x, y) ∈ D') (h₁ : (x - 1, y + 1) ∈ D') (h₂ : (x - 1, y) ∈ D') (hy : 1 ≤ H.depth y)
    (hy' : 1 ≤ H.depth (y - 1)) {p : ℝ × ℝ} (hp : T.Mem (H.pos x y).tile p) :
    α * p.1 + β * p.2 ≤ c := by
  have all := H.height_le nb deep α β bound
  have e₂ : (T.s (T.s (H.pos x y))).pt = (H.pos (x - 1) y).pt := H.pt_s_inv_pos hy' x
  refine height_le_of_mem hp α β (all (x, y) h₀) ?_ ?_
  · rw [H.pt_s_pos hy]
    exact all (x - 1, y + 1) h₁
  · rw [e₂]
    exact all (x - 1, y) h₂

end HalfPlane
end Tiling
end Repeats
