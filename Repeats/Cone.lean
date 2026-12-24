module

public import Repeats.Classes
public import Repeats.Newton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The half-plane: the places of a class in a cone

From a place `q` the two steps `(1, 1)` and `(-2, 1)` into the half-plane keep the class
`x + 2 y` modulo 3 and span a cone of 120°: `H.cone q P R`. Along these steps the difference of a
power of `1 + E + E²` of the sides is the next power (`sub_P`, `sub_R`). So where the power `m + 1`
kills the rows, the sides have constant differences of order `m` on the cone (`Class.top`).
-/

@[expose] public section

namespace Repeats
namespace Tiling
namespace HalfPlane
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

open Classical in
/-- The direction into the half-plane. -/
noncomputable def up : ℤ := if H.R = T.Q then 1 else -1

theorem depth_eq (y : ℤ) : H.depth y = H.up * y := by
  unfold depth up
  split_ifs <;> simp

theorem up_mul_up : H.up * H.up = 1 := by
  unfold up
  split_ifs <;> rfl

theorem depth_add_up (y n : ℤ) : H.depth (y + H.up * n) = H.depth y + n := by
  rw [depth_eq, depth_eq, mul_add, ← mul_assoc, up_mul_up, one_mul]

/-- The place with the coordinates `(P, R)` in the cone at `q`. -/
noncomputable def cone (q : ℤ × ℤ) (P R : ℕ) : ℤ × ℤ :=
  (q.1 + H.up * (P - 2 * R), q.2 + H.up * (P + R))

theorem depth_cone (q : ℤ × ℤ) (P R : ℕ) : H.depth (H.cone q P R).2 = H.depth q.2 + P + R := by
  rw [cone, depth_add_up, add_assoc]

theorem abs_cone_le (q : ℤ × ℤ) (P R : ℕ) : |(H.cone q P R).1| ≤ |q.1| + P + 2 * R := by
  have h := neg_abs_le q.1
  have h' := le_abs_self q.1
  unfold cone up
  split_ifs <;> exact abs_le.2 ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem class_cone (q : ℤ × ℤ) (P R : ℕ) :
    ((H.cone q P R).1 + 2 * (H.cone q P R).2) % 3 = (q.1 + 2 * q.2) % 3 := by
  unfold cone up
  split_ifs <;> dsimp only <;> omega

theorem cone_add (q : ℤ × ℤ) (a b : ℤ) (P R : ℕ) :
    H.cone (q.1 + a, q.2 + b) P R = ((H.cone q P R).1 + a, (H.cone q P R).2 + b) := by
  unfold cone
  ext <;> dsimp only <;> ring

theorem cone_succ_left (q : ℤ × ℤ) (P R : ℕ) :
    H.cone q (P + 1) R = ((H.cone q P R).1 + H.up, (H.cone q P R).2 + H.up) := by
  unfold cone
  ext <;> dsimp only <;> push_cast <;> ring

theorem cone_succ_right (q : ℤ × ℤ) (P R : ℕ) :
    H.cone q P (R + 1) = ((H.cone q P R).1 - 2 * H.up, (H.cone q P R).2 + H.up) := by
  unfold cone
  ext <;> dsimp only <;> push_cast <;> ring

/-- A sector of slope at least two contains the cones at its places. -/
theorem cone_mem {s : ℕ} (hs : 2 ≤ s) {q : ℤ × ℤ} (h : |q.1| ≤ s * H.depth q.2) (P R : ℕ) :
    |(H.cone q P R).1| ≤ s * H.depth (H.cone q P R).2 := by
  have h₁ := H.abs_cone_le q P R
  have h₂ : (2 : ℤ) * (P + R) ≤ s * (P + R) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  rw [depth_cone]
  linarith

open Classical in
/-- Where the sum of three sides starts that is the difference along the first step. -/
noncomputable def offP : ℤ × ℤ := if H.R = T.Q then (0, 0) else (-1, -1)

open Classical in
/-- The same for the second step. -/
noncomputable def offR : ℤ × ℤ := if H.R = T.Q then (-2, 0) else (0, -1)

theorem offP_spec (y : ℤ) : H.depth y ≤ H.depth (y + H.offP.2) ∧ -2 ≤ H.offP.1 ∧ H.offP.1 ≤ 0 ∧
    (H.offP.1 + 2 * H.offP.2) % 3 = 0 := by
  unfold depth offP
  split_ifs <;> exact ⟨by dsimp only; omega, by decide, by decide, by decide⟩

theorem offR_spec (y : ℤ) : H.depth y ≤ H.depth (y + H.offR.2) ∧ -2 ≤ H.offR.1 ∧ H.offR.1 ≤ 0 ∧
    (H.offR.1 + 2 * H.offR.2) % 3 = 1 := by
  unfold depth offR
  split_ifs <;> exact ⟨by dsimp only; omega, by decide, by decide, by decide⟩

theorem rel_iterate_S_val (k : ℕ) {y : ℤ} (hy : 1 ≤ H.depth y) (x : ℤ) :
    Rel (S^[k] H.val) x y :=
  rel_iterate_S k x fun a _ _ => H.rel_val hy a

/-- The difference along the first step. -/
theorem sub_P (k : ℕ) {x y : ℤ} (hy : 1 ≤ H.depth y) :
    S^[k] H.val (x + H.up) (y + H.up) - S^[k] H.val x y =
      -H.up * S^[k + 1] H.val (x + H.offP.1) (y + H.offP.2) := by
  rw [Function.iterate_succ_apply']
  by_cases hR : H.R = T.Q
  · have h := H.rel_iterate_S_val k hy (x + 1)
    rw [show H.up = 1 from ite_eq_left hR, show H.offP = (0, 0) from ite_eq_left hR]
    unfold Rel at h
    rw [S]
    rw [show x + 1 + 1 = x + 2 by ring] at h
    simp only [add_zero]
    linarith
  · have e : ∀ y, H.depth y = -y := fun y => ite_eq_right hR
    have h := H.rel_iterate_S_val k (y := y - 1) (by rw [e] at hy ⊢; omega) x
    rw [show H.up = -1 from ite_eq_right hR, show H.offP = (-1, -1) from ite_eq_right hR]
    unfold Rel at h
    rw [S]
    rw [sub_add_cancel] at h
    simp only [← sub_eq_add_neg, sub_add_cancel]
    rw [show x - 1 + 2 = x + 1 by ring]
    linarith

/-- The difference along the second step. -/
theorem sub_R (k : ℕ) {x y : ℤ} (hy : 1 ≤ H.depth y) :
    S^[k] H.val (x - 2 * H.up) (y + H.up) - S^[k] H.val x y =
      -H.up * S^[k + 1] H.val (x + H.offR.1) (y + H.offR.2) := by
  rw [Function.iterate_succ_apply']
  by_cases hR : H.R = T.Q
  · have h := H.rel_iterate_S_val k hy (x - 2)
    rw [show H.up = 1 from ite_eq_left hR, show H.offR = (-2, 0) from ite_eq_left hR]
    unfold Rel at h
    rw [S]
    simp only [add_zero, ← sub_eq_add_neg, mul_one, sub_add_cancel]
    linarith
  · have e : ∀ y, H.depth y = -y := fun y => ite_eq_right hR
    have h := H.rel_iterate_S_val k (y := y - 1) (by rw [e] at hy ⊢; omega) x
    rw [show H.up = -1 from ite_eq_right hR, show H.offR = (0, -1) from ite_eq_right hR]
    unfold Rel at h
    rw [S]
    rw [sub_add_cancel] at h
    simp only [add_zero, ← sub_eq_add_neg]
    rw [show x - 2 * -1 = x + 2 by ring]
    linarith

variable {H} in
/-- **The sides have constant differences on a cone.** If the power `m + 1` of `1 + E + E²` kills
the rows of a sector, the power `m - d` has constant differences of order `d` on the cones of the
sector, and they are the values of the power `m`. -/
theorem Class.top {m s d₁ : ℕ} {β : ℤ → ℤ} (hs : 2 ≤ s) (hd : 1 ≤ d₁) (cls : H.Class m s d₁ β) :
    ∀ d, d ≤ m → ∀ q : ℤ × ℤ, d₁ ≤ H.depth q.2 → |q.1| + 2 * d ≤ s * H.depth q.2 →
      Top d (fun j => (-H.up) ^ d * β (q.1 + 2 * q.2 + j))
        fun P R => S^[m - d] H.val (H.cone q P R).1 (H.cone q P R).2 := by
  intro d
  induction d with
  | zero =>
    intro _ q h₁ h₂ P R
    rw [Nat.cast_zero, mul_zero, add_zero] at h₂
    have := H.depth_cone q P R
    show S^[m] H.val (H.cone q P R).1 (H.cone q P R).2 = (-H.up) ^ 0 * β (q.1 + 2 * q.2 + (0 : ℕ))
    rw [pow_zero, one_mul, Nat.cast_zero, add_zero,
      cls.2.2 _ _ (by omega) (H.cone_mem hs h₂ P R)]
    exact cls.1 _ _ (H.class_cone q P R)
  | succ d ih =>
    intro hm q h₁ h₂
    push_cast at h₂
    have deep : ∀ P R : ℕ, 1 ≤ H.depth (H.cone q P R).2 := fun P R => by
      have := H.depth_cone q P R
      omega
    have next : ∀ off : ℤ × ℤ, H.depth q.2 ≤ H.depth (q.2 + off.2) → -2 ≤ off.1 → off.1 ≤ 0 →
        Top d (fun j => (-H.up) ^ d * β (q.1 + off.1 + 2 * (q.2 + off.2) + j)) fun P R =>
          S^[m - d] H.val (H.cone (q.1 + off.1, q.2 + off.2) P R).1
            (H.cone (q.1 + off.1, q.2 + off.2) P R).2 := by
      intro off o₁ o₂ o₃
      refine ih (by omega) (q.1 + off.1, q.2 + off.2) (h₁.trans o₁) ?_
      have mono : (s : ℤ) * H.depth q.2 ≤ s * H.depth (q.2 + off.2) :=
        mul_le_mul_of_nonneg_left o₁ (Int.natCast_nonneg _)
      have a₁ := neg_abs_le q.1
      have a₂ := le_abs_self q.1
      have a₃ : |q.1 + off.1| ≤ |q.1| + 2 := abs_le.2 ⟨by omega, by omega⟩
      show |q.1 + off.1| + 2 * (d : ℤ) ≤ s * H.depth (q.2 + off.2)
      omega
    have e : m - (d + 1) + 1 = m - d := by omega
    obtain ⟨p₁, p₂, p₃, p₄⟩ := H.offP_spec q.2
    obtain ⟨r₁, r₂, r₃, r₄⟩ := H.offR_spec q.2
    refine ⟨((next H.offP p₁ p₂ p₃).map (AddMonoidHom.mulLeft (-H.up))).congr (fun j => ?_)
      fun P R => ?_, ((next H.offR r₁ r₂ r₃).map (AddMonoidHom.mulLeft (-H.up))).congr
      (fun j => ?_) fun P R => ?_⟩
    · show -H.up * ((-H.up) ^ d * β (q.1 + H.offP.1 + 2 * (q.2 + H.offP.2) + j)) = _
      rw [← mul_assoc, ← pow_succ', cls.1 _ (q.1 + 2 * q.2 + j) (by omega)]
    · have := H.sub_P (m - (d + 1)) (x := (H.cone q P R).1) (deep P R)
      rw [e] at this
      simp only [dP, AddMonoidHom.coe_mulLeft, H.cone_add, H.cone_succ_left]
      exact this.symm
    · show -H.up * ((-H.up) ^ d * β (q.1 + H.offR.1 + 2 * (q.2 + H.offR.2) + j)) = _
      rw [← mul_assoc, ← pow_succ', cls.1 _ (q.1 + 2 * q.2 + (j + 1 : ℕ)) (by push_cast; omega)]
    · have := H.sub_R (m - (d + 1)) (x := (H.cone q P R).1) (deep P R)
      rw [e] at this
      simp only [dR, AddMonoidHom.coe_mulLeft, H.cone_add, H.cone_succ_right]
      exact this.symm

end HalfPlane
end Tiling
end Repeats
