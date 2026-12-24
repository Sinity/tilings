module

public import Repeats.Cone
public import Repeats.Places
public import Repeats.Link
public import Repeats.Root
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The half-plane: the corners on a cone

The corner of the flag at a place, as a complex number, changes from a place to the next one by a
side times a unit vector, and the unit vectors of the three lines differ by powers of a third root
of unity `ρ`. So where the power `m + 1` of `1 + E + E²` kills the rows of a sector and the power
`m` does not, the corners have constant differences of order `m + 1` on the cones of the sector,
with the values `κ ρ ^ j` for one `κ ≠ 0` (`Class.exists_top_corner`): to the first order the
corners are a power of a complex coordinate.
-/

@[expose] public section

namespace Repeats
open Triangles

namespace Tiling

/-- The unit vector on a line as a complex number. -/
noncomputable def wc (l : ZMod 3) : ℂ := emb (w l)

theorem wc_add_one (l : ZMod 3) : wc (l + 1) = ρ ^ 2 * wc l := by
  have hi : ∀ l m : ZMod 3, m = l + 1 →
      (![1, 0, -1] : ZMod 3 → ℤ) m - (![0, -1, 1] : ZMod 3 → ℤ) l = 0 ∧
      (![0, -1, 1] : ZMod 3 → ℤ) m + (![1, 0, -1] : ZMod 3 → ℤ) l +
        (![0, -1, 1] : ZMod 3 → ℤ) l = 0 := by decide +kernel
  obtain ⟨m, hm⟩ : ∃ m, m = l + 1 := ⟨_, rfl⟩
  obtain ⟨h₁, h₂⟩ := hi l m hm
  obtain ⟨a, ha⟩ : ∃ a, a = (![1, 0, -1] : ZMod 3 → ℤ) l := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (![0, -1, 1] : ZMod 3 → ℤ) l := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = (![1, 0, -1] : ZMod 3 → ℤ) m := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = (![0, -1, 1] : ZMod 3 → ℤ) m := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hb'] at h₂
  rw [← hb, ← ha'] at h₁
  obtain rfl : a' = b := by omega
  obtain rfl : b' = -a - a' := by omega
  rw [← hm, wc, wc, w_eq, w_eq, emb_mk, emb_mk, ← ha, ← hb, ← ha', ← hb', ρ]
  push_cast
  linear_combination (-((a : ℂ) + a' * ω - a')) * ω_sq

theorem wc_ne_zero (l : ZMod 3) : wc l ≠ 0 := by
  have hi : ∀ l : ZMod 3, (![1, 0, -1] : ZMod 3 → ℤ) l * (![1, 0, -1] : ZMod 3 → ℤ) l +
      (![0, -1, 1] : ZMod 3 → ℤ) l * (![0, -1, 1] : ZMod 3 → ℤ) l ≠ 0 := by decide +kernel
  intro h
  have e : w l = 0 := emb_injective (h.trans (by simp [emb, pt] : (0 : ℂ) = emb 0))
  rw [w_eq] at e
  have e₁ : (((![1, 0, -1] : ZMod 3 → ℤ) l : ℤ) : ℝ) = 0 := congrArg Prod.fst e
  have e₂ : (((![0, -1, 1] : ZMod 3 → ℤ) l : ℤ) : ℝ) = 0 := congrArg Prod.snd e
  refine hi l ?_
  rw [Int.cast_eq_zero.1 e₁, Int.cast_eq_zero.1 e₂]
  rfl

namespace HalfPlane
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

theorem line_add_up {y : ℤ} (hy : 1 ≤ H.depth y) (x : ℤ) :
    (H.pos x (y + H.up)).line = (H.pos x y).line + 2 * (H.up : ZMod 3) := by
  by_cases hR : H.R = T.Q
  · rw [show H.up = 1 from ite_eq_left hR, H.line_up hy, Int.cast_one, mul_one]
  · have e : ∀ y, H.depth y = -y := fun y => ite_eq_right hR
    have h := H.line_up (y := y - 1) (by rw [e] at hy ⊢; omega) x
    rw [sub_add_cancel] at h
    rw [show H.up = -1 from ite_eq_right hR, ← sub_eq_add_neg, h]
    push_cast
    ring

/-- The line at a place is its class, up to a constant. -/
theorem exists_line : ∃ L : ZMod 3, ∀ x y : ℤ, 1 ≤ H.depth y →
    (H.pos x y).line = L + ((x + 2 * y : ℤ) : ZMod 3) := by
  have col : ∀ d : ℕ, (H.pos 0 (H.up * (d + 1))).line =
      (H.pos 0 H.up).line + 2 * (H.up : ZMod 3) * d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hy : 1 ≤ H.depth (H.up * (d + 1)) := by
        rw [H.depth_eq, ← mul_assoc, H.up_mul_up, one_mul]
        omega
      rw [show H.up * (((d + 1 : ℕ) : ℤ) + 1) = H.up * (d + 1) + H.up by push_cast; ring,
        H.line_add_up hy, ih]
      push_cast
      ring
  have row : ∀ x y : ℤ, (H.pos x y).line = (H.pos 0 y).line + (x : ZMod 3) := by
    intro x y
    induction x using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [H.line_right, ih]
      push_cast
      ring
    | pred i ih =>
      have h := H.line_right (-(i : ℤ) - 1) y
      rw [sub_add_cancel] at h
      rw [eq_sub_of_add_eq h.symm, ih]
      push_cast
      ring
  refine ⟨(H.pos 0 H.up).line - 2 * (H.up : ZMod 3), fun x y hy => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, H.depth y = d + 1 := ⟨(H.depth y - 1).toNat, by omega⟩
  have ey : y = H.up * (d + 1) := by rw [← hd, H.depth_eq, ← mul_assoc, H.up_mul_up, one_mul]
  rw [row x y, ey, col]
  push_cast
  ring

/-- The corner of the flag at a place, as a complex number. -/
noncomputable def corner (z : ℤ × ℤ) : ℂ := emb (H.pos z.1 z.2).pt

/-- The side at a place as a complex number: the signed side times the unit vector on its line. -/
noncomputable def edge (z : ℤ × ℤ) : ℂ := H.val z.1 z.2 * wc (H.pos z.1 z.2).line

theorem corner_right (x y : ℤ) :
    H.corner (x + 1, y) = H.corner (x, y) + ρ ^ 2 * H.edge (x + 1, y) := by
  have e : emb (w ((H.pos x y).line + 2)) = ρ ^ 2 * wc ((H.pos x y).line + 1) := by
    rw [show (H.pos x y).line + 2 = (H.pos x y).line + 1 + 1 by ring]
    exact wc_add_one _
  show emb (H.pos (x + 1) y).pt = emb (H.pos x y).pt +
    ρ ^ 2 * (((H.pos (x + 1) y).a : ℂ) * wc (H.pos (x + 1) y).line)
  rw [H.pt_right, emb_add_smul, H.line_right, e]
  push_cast
  ring

theorem corner_up {y : ℤ} (hy : 1 ≤ H.depth y) (x : ℤ) :
    H.corner (x, y + 1) = H.corner (x, y) - ρ * H.edge (x + 1, y) := by
  have e : wc (H.pos x y).line = ρ * wc ((H.pos x y).line + 1) := by
    rw [wc_add_one]
    linear_combination (-wc (H.pos x y).line) * ρ_cube
  have p : (H.pos x (y + 1)).pt =
      (H.pos x y).pt + (-((H.pos (x + 1) y).a : ℝ)) • w (H.pos x y).line := by
    rw [H.pt_up hy, neg_smul, sub_eq_add_neg]
  show emb (H.pos x (y + 1)).pt = emb (H.pos x y).pt -
    ρ * (((H.pos (x + 1) y).a : ℂ) * wc (H.pos (x + 1) y).line)
  rw [p, emb_add_smul, H.line_right]
  show _ + _ * wc (H.pos x y).line = _
  rw [e]
  push_cast
  ring

/-- The step `(1, 1)`. -/
theorem corner_add_add (z : ℤ × ℤ) (hy : 1 ≤ H.depth z.2) : H.corner (z.1 + 1, z.2 + 1) -
    H.corner z = ρ ^ 2 * H.edge (z.1 + 1, z.2) - ρ * H.edge (z.1 + 2, z.2) := by
  have h₁ : H.corner (z.1 + 1, z.2) = H.corner z + ρ ^ 2 * H.edge (z.1 + 1, z.2) :=
    H.corner_right z.1 z.2
  have h₂ := H.corner_up hy (z.1 + 1)
  rw [show z.1 + 1 + 1 = z.1 + 2 by ring] at h₂
  linear_combination h₂ + h₁

/-- The step `(-2, 1)`. -/
theorem corner_sub_add (z : ℤ × ℤ) (hy : 1 ≤ H.depth z.2) : H.corner (z.1 - 2, z.2 + 1) -
    H.corner z = H.edge (z.1 - 1, z.2) - ρ ^ 2 * H.edge z := by
  have h₁ := H.corner_up hy (z.1 - 2)
  have h₂ := H.corner_right (z.1 - 2) z.2
  have h₃ : H.corner (z.1 - 1 + 1, z.2) = H.corner (z.1 - 1, z.2) +
      ρ ^ 2 * H.edge (z.1 - 1 + 1, z.2) := H.corner_right (z.1 - 1) z.2
  rw [show z.1 - 2 + 1 = z.1 - 1 by ring] at h₁ h₂
  rw [sub_add_cancel] at h₃
  have h₃' : H.corner z = H.corner (z.1 - 1, z.2) + ρ ^ 2 * H.edge z := h₃
  linear_combination h₁ - h₂ - h₃' - H.edge (z.1 - 1, z.2) * ρ_sq

/-- The step `(-1, -1)`. -/
theorem corner_sub_sub (z : ℤ × ℤ) (hy : 1 ≤ H.depth (z.2 - 1)) : H.corner (z.1 - 1, z.2 - 1) -
    H.corner z = ρ * H.edge (z.1, z.2 - 1) - ρ ^ 2 * H.edge z := by
  have h₁ := H.corner_right (z.1 - 1) z.2
  have h₂ := H.corner_up hy (z.1 - 1)
  simp only [sub_add_cancel] at h₁ h₂
  have h₁' : H.corner z = H.corner (z.1 - 1, z.2) + ρ ^ 2 * H.edge z := h₁
  linear_combination -h₁' - h₂

/-- The step `(2, -1)`. -/
theorem corner_add_sub (z : ℤ × ℤ) (hy : 1 ≤ H.depth (z.2 - 1)) : H.corner (z.1 + 2, z.2 - 1) -
    H.corner z = ρ ^ 2 * H.edge (z.1 + 1, z.2) - H.edge (z.1 + 2, z.2 - 1) := by
  have h₁ : H.corner (z.1 + 1, z.2) = H.corner z + ρ ^ 2 * H.edge (z.1 + 1, z.2) :=
    H.corner_right z.1 z.2
  have h₂ := H.corner_up hy (z.1 + 1)
  have h₃ := H.corner_right (z.1 + 1) (z.2 - 1)
  simp only [sub_add_cancel] at h₂
  rw [show z.1 + 1 + 1 = z.1 + 2 by ring] at h₂ h₃
  linear_combination h₃ - h₂ + h₁ + H.edge (z.1 + 2, z.2 - 1) * ρ_sq

variable {H} in
/-- The sides as complex numbers have constant differences on a cone. -/
theorem Class.top_edge {m s d₁ : ℕ} {β : ℤ → ℤ} (hs : 2 ≤ s) (hd : 1 ≤ d₁)
    (cls : H.Class m s d₁ β) {L : ZMod 3}
    (hL : ∀ x y : ℤ, 1 ≤ H.depth y → (H.pos x y).line = L + ((x + 2 * y : ℤ) : ZMod 3))
    {q : ℤ × ℤ} {c : ℤ} (hc : q.1 + 2 * q.2 = c) (h₁ : d₁ ≤ H.depth q.2)
    (h₂ : |q.1| + 2 * m ≤ s * H.depth q.2) :
    Top m (fun j => (((-H.up) ^ m * β (c + j) : ℤ) : ℂ) * wc (L + (c : ZMod 3)))
      fun P R => H.edge (H.cone q P R) := by
  subst hc
  refine ((cls.top hs hd m le_rfl q h₁ h₂).map
    ((AddMonoidHom.mulRight (wc (L + ((q.1 + 2 * q.2 : ℤ) : ZMod 3)))).comp
      (Int.castAddHom ℂ))).congr (fun j => rfl) fun P R => ?_
  have deep : 1 ≤ H.depth (H.cone q P R).2 := by
    have := H.depth_cone q P R
    omega
  show ((S^[m - m] H.val (H.cone q P R).1 (H.cone q P R).2 : ℤ) : ℂ) * _ =
    H.val (H.cone q P R).1 (H.cone q P R).2 * wc (H.pos (H.cone q P R).1 (H.cone q P R).2).line
  rw [Nat.sub_self, Function.iterate_zero, id_eq, hL _ _ deep,
    (ZMod.intCast_eq_intCast_iff' ((H.cone q P R).1 + 2 * (H.cone q P R).2) (q.1 + 2 * q.2) 3).2
      (by exact_mod_cast H.class_cone q P R)]

variable {H} in
/-- **The corners have constant differences on a cone.** Let the power `m + 1` of `1 + E + E²` kill
the rows of a sector, but not the power `m`. Then the differences of order `m + 1` of the corners
on the cones of the sector are `κ ρ ^ j`, with the same `κ ≠ 0` for all cones. -/
theorem Class.exists_top_corner {m s d₁ : ℕ} {β : ℤ → ℤ} (hs : 2 ≤ s) (hd : 1 ≤ d₁)
    (cls : H.Class m s d₁ β) {c₀ : ℤ} (hβ : β c₀ ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ q : ℤ × ℤ, d₁ ≤ H.depth q.2 → |q.1| + 2 * m + 2 ≤ s * H.depth q.2 →
      Top (m + 1) (fun j => κ * ρ ^ j) fun P R => H.corner (H.cone q P R) := by
  obtain ⟨L, hL⟩ := H.exists_line
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ε = (-H.up) ^ m := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℤ → ℂ, ∀ c, W c = wc (L + (c : ZMod 3)) := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℂ, ∀ c, G c = β (c + 1) * ρ - β (c + 2) * ρ ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have per : ∀ a b : ℤ, a % 3 = b % 3 → (β a : ℂ) = β b := fun a b h => by rw [cls.1 a b h]
  have sum : ∀ c : ℤ, (β c : ℂ) + β (c + 1) + β (c + 2) = 0 := fun c => by
    exact_mod_cast cls.2.1 c
  -- the unit vectors and the values of `β` from a class to the next one
  have W₁ : ∀ c, W (c + 1) = ρ ^ 2 * W c := fun c => by
    rw [hW, hW, Int.cast_add, Int.cast_one, ← add_assoc, wc_add_one]
  have W₂ : ∀ c, W (c + 2) = ρ * W c := fun c => by
    rw [show c + 2 = c + 1 + 1 by ring, W₁, W₁]
    linear_combination (ρ * W c) * ρ_cube
  have W₁' : ∀ c, W (c + -1) = ρ * W c := fun c => by
    have h := W₁ (c + -1)
    rw [neg_add_cancel_right] at h
    linear_combination (-ρ) * h - W (c + -1) * ρ_cube
  have W₂' : ∀ c, W (c + -2) = ρ ^ 2 * W c := fun c => by
    have h := W₂ (c + -2)
    rw [neg_add_cancel_right] at h
    linear_combination (-ρ ^ 2) * h - W (c + -2) * ρ_cube
  have G₁ : ∀ c, G (c + 1) = ρ * G c := fun c => by
    rw [hG, hG, show c + 1 + 1 = c + 2 by ring, per (c + 1 + 2) c (by omega)]
    linear_combination (-ρ ^ 2) * sum c + ((β (c + 2) : ℂ) * ρ) * ρ_sq
  have Gj : ∀ (c : ℤ) (j : ℕ), G (c + j) = G c * ρ ^ j := by
    intro c j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring, G₁, ih, pow_succ]
      ring
  have K₁ : ∀ c, W (c + 1) * G (c + 1) = W c * G c := fun c => by
    rw [W₁, G₁]
    linear_combination (W c * G c) * ρ_cube
  have K : ∀ c, W c * G c = W 0 * G 0 := by
    intro c
    induction c using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [K₁, ih]
    | pred i ih =>
      have h := K₁ (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, ih]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = ((H.up * ε : ℤ) : ℂ) * (W 0 * G 0) := ⟨_, rfl⟩
  have key : ∀ (c : ℤ) (j : ℕ), κ * ρ ^ j =
      ((H.up * ε : ℤ) : ℂ) * W c * (β (c + j + 1) * ρ - β (c + j + 2) * ρ ^ 2) := by
    intro c j
    rw [hκ, ← K c, ← hG (c + j), Gj c j]
    ring
  refine ⟨κ, ?_, fun q h₁ h₂ => ?_⟩
  · -- `κ ≠ 0`
    have G₀ : G 0 ≠ 0 := by
      intro h
      rw [hG] at h
      norm_num at h
      have h' : ((β 1 + β 2 : ℤ) : ℂ) * ρ + (β 2 : ℤ) = 0 := by
        push_cast
        linear_combination h + (β 2 : ℂ) * ρ_sq
      have i := congrArg Complex.im h'
      rw [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.intCast_im, ρ_im, zero_mul, add_zero, add_zero, Complex.zero_im] at i
      have n₀ : β 1 + β 2 = 0 := by
        have pos : (0 : ℝ) < √3 / 2 := by positivity
        exact_mod_cast (mul_eq_zero.1 i).resolve_right pos.ne'
      have b₂ : β 2 = 0 := by
        rw [n₀] at h'
        simpa using h'
      have s₀ := cls.2.1 0
      norm_num at s₀
      have e := cls.1 c₀ (c₀ % 3) (by omega)
      have r : c₀ % 3 = 0 ∨ c₀ % 3 = 1 ∨ c₀ % 3 = 2 := by omega
      rcases r with r | r | r <;> rw [r] at e <;> omega
    have up₀ : H.up ≠ 0 := fun h => by simpa [h] using H.up_mul_up
    rw [hκ, hW]
    exact mul_ne_zero
      (Int.cast_ne_zero.2 (mul_ne_zero up₀ (hε ▸ pow_ne_zero m (neg_ne_zero.2 up₀))))
      (mul_ne_zero (wc_ne_zero _) G₀)
  obtain ⟨c, hc⟩ : ∃ c, c = q.1 + 2 * q.2 := ⟨_, rfl⟩
  have deep : ∀ P R : ℕ, 1 ≤ H.depth (H.cone q P R).2 := fun P R => by
    have := H.depth_cone q P R
    omega
  -- the sides at a shifted place
  have E : ∀ a b γ : ℤ, a + 2 * b = γ → -2 ≤ a → a ≤ 2 → H.depth q.2 ≤ H.depth (q.2 + b) →
      Top m (fun j => ((ε * β (c + γ + j) : ℤ) : ℂ) * W (c + γ))
        fun P R => H.edge ((H.cone q P R).1 + a, (H.cone q P R).2 + b) := by
    intro a b γ hγ ha ha' hb
    have mono : (s : ℤ) * H.depth q.2 ≤ s * H.depth (q.2 + b) :=
      mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg _)
    have a₁ := neg_abs_le q.1
    have a₂ := le_abs_self q.1
    have a₃ : |q.1 + a| ≤ |q.1| + 2 := abs_le.2 ⟨by omega, by omega⟩
    have top := cls.top_edge hs hd hL (q := (q.1 + a, q.2 + b)) (c := c + γ)
      (show q.1 + a + 2 * (q.2 + b) = c + γ by rw [hc, ← hγ]; ring) (h₁.trans hb)
      (show |q.1 + a| + 2 * (m : ℤ) ≤ s * H.depth (q.2 + b) by omega)
    exact top.congr (fun j => by rw [hε, hW]) fun P R => by rw [H.cone_add]
  have comb : ∀ (a₁ b₁ γ₁ a₂ b₂ γ₂ : ℤ) (k₁ k₂ : ℂ) (τ : ℕ → ℂ) (f : ℕ → ℕ → ℂ),
      a₁ + 2 * b₁ = γ₁ → a₂ + 2 * b₂ = γ₂ → -2 ≤ a₁ → a₁ ≤ 2 → -2 ≤ a₂ → a₂ ≤ 2 →
      H.depth q.2 ≤ H.depth (q.2 + b₁) → H.depth q.2 ≤ H.depth (q.2 + b₂) →
      (∀ j : ℕ, k₁ * (((ε * β (c + γ₁ + j) : ℤ) : ℂ) * W (c + γ₁)) +
        k₂ * (((ε * β (c + γ₂ + j) : ℤ) : ℂ) * W (c + γ₂)) = τ j) →
      (∀ P R : ℕ, k₁ * H.edge ((H.cone q P R).1 + a₁, (H.cone q P R).2 + b₁) +
        k₂ * H.edge ((H.cone q P R).1 + a₂, (H.cone q P R).2 + b₂) = f P R) → Top m τ f :=
    fun a₁ b₁ γ₁ a₂ b₂ γ₂ k₁ k₂ τ f hγ₁ hγ₂ l₁ u₁ l₂ u₂ hb₁ hb₂ hτ hf =>
      (((E a₁ b₁ γ₁ hγ₁ l₁ u₁ hb₁).map (AddMonoidHom.mulLeft k₁)).add
        ((E a₂ b₂ γ₂ hγ₂ l₂ u₂ hb₂).map (AddMonoidHom.mulLeft k₂))).congr hτ hf
  by_cases hR : H.R = T.Q
  · have hup : H.up = 1 := ite_eq_left hR
    refine ⟨comb 1 0 1 2 0 2 (ρ ^ 2) (-ρ) _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp) (fun j => ?_) fun P R => ?_,
      comb (-1) 0 (-1) 0 0 0 1 (-ρ ^ 2) _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp) (fun j => ?_) fun P R => ?_⟩
    · rw [key c j, W₁, W₂, hup]
      push_cast
      rw [per (c + 1 + j) (c + j + 1) (by omega), per (c + 2 + j) (c + j + 2) (by omega)]
      linear_combination ((ε : ℂ) * W c * β (c + j + 1) * ρ) * ρ_cube
    · have h := H.corner_add_add (H.cone q P R) (deep P R)
      have e : H.cone q (P + 1) R = ((H.cone q P R).1 + 1, (H.cone q P R).2 + 1) := by
        rw [H.cone_succ_left, hup]
      simp only [dP, add_zero]
      rw [e, h]
      ring
    · show _ = κ * ρ ^ (j + 1)
      rw [key c (j + 1), W₁', add_zero, hup]
      push_cast
      rw [per (c + -1 + j) (c + j + 2) (by omega), per (c + (j + 1) + 1) (c + j + 2) (by omega),
        per (c + (j + 1) + 2) (c + j) (by omega)]
      ring
    · have h := H.corner_sub_add (H.cone q P R) (deep P R)
      have e : H.cone q P (R + 1) = ((H.cone q P R).1 - 2, (H.cone q P R).2 + 1) := by
        rw [H.cone_succ_right, hup, mul_one]
      simp only [dR, add_zero, Prod.mk.eta, ← sub_eq_add_neg]
      rw [e, h]
      ring
  · have hup : H.up = -1 := ite_eq_right hR
    have dep : ∀ y, H.depth y = -y := fun y => ite_eq_right hR
    have deep' : ∀ P R : ℕ, 1 ≤ H.depth ((H.cone q P R).2 - 1) := fun P R => by
      have := deep P R
      rw [dep] at this ⊢
      omega
    have down : H.depth q.2 ≤ H.depth (q.2 + -1) := by
      rw [dep, dep]
      omega
    refine ⟨comb 0 (-1) (-2) 0 0 0 ρ (-ρ ^ 2) _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) down (by simp) (fun j => ?_) fun P R => ?_,
      comb 1 0 1 2 (-1) 0 (ρ ^ 2) (-1) _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp) down (fun j => ?_) fun P R => ?_⟩
    · rw [key c j, W₂', add_zero, hup]
      push_cast
      rw [per (c + -2 + j) (c + j + 1) (by omega)]
      linear_combination ((ε : ℂ) * W c * β (c + j + 1) * ρ) * ρ_sq -
        ((ε : ℂ) * W c * ρ ^ 2) * sum (c + j)
    · have h := H.corner_sub_sub (H.cone q P R) (deep' P R)
      have e : H.cone q (P + 1) R = ((H.cone q P R).1 - 1, (H.cone q P R).2 - 1) := by
        rw [H.cone_succ_left, hup, ← sub_eq_add_neg, ← sub_eq_add_neg]
      simp only [dP, add_zero, Prod.mk.eta, ← sub_eq_add_neg]
      rw [e, h]
      ring
    · show _ = κ * ρ ^ (j + 1)
      rw [key c (j + 1), W₁, add_zero, hup]
      push_cast
      rw [per (c + 1 + j) (c + j + 1) (by omega), per (c + (j + 1) + 1) (c + j + 2) (by omega),
        per (c + (j + 1) + 2) (c + j) (by omega)]
      linear_combination ((ε : ℂ) * W c * ρ * β (c + j + 1)) * ρ_cube +
        ((ε : ℂ) * W c * ρ) * sum (c + j) - ((ε : ℂ) * W c * β (c + j)) * ρ_sq
    · have h := H.corner_add_sub (H.cone q P R) (deep' P R)
      have e : H.cone q P (R + 1) = ((H.cone q P R).1 + 2, (H.cone q P R).2 - 1) := by
        rw [H.cone_succ_right, hup, mul_neg, mul_one, sub_neg_eq_add, ← sub_eq_add_neg]
      simp only [dR, add_zero, ← sub_eq_add_neg]
      rw [e, h]
      ring

end HalfPlane
end Tiling
end Repeats
