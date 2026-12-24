module

public import Repeats.Rows
import Mathlib.Tactic.Linarith

/-!
# The half-plane: the last power of `1 + E + E²` before the rows of a sector are killed

If the power `m + 1` of `1 + E + E²` kills the rows of a sector, the power `m` gives there a
function of the class `x + 2 y` modulo 3, and its three values have sum zero.
-/

@[expose] public section

namespace Repeats
namespace Tiling
namespace HalfPlane
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

/-- The power `k` of `1 + E + E²` kills the rows of the sector `|x| ≤ s · depth` from the depth
`d₁` on. -/
def Kills (k s d₁ : ℕ) : Prop :=
  ∀ x y : ℤ, d₁ ≤ H.depth y → |x| ≤ s * H.depth y → S^[k] H.val x y = 0

/-- The power `m` of `1 + E + E²` gives the function `β` of the class in this sector. -/
def Class (m s d₁ : ℕ) (β : ℤ → ℤ) : Prop :=
  (∀ a b : ℤ, a % 3 = b % 3 → β a = β b) ∧ (∀ c, β c + β (c + 1) + β (c + 2) = 0) ∧
    ∀ x y : ℤ, d₁ ≤ H.depth y → |x| ≤ s * H.depth y → S^[m] H.val x y = β (x + 2 * y)

variable {H} in
theorem Kills.exists_class {m s d₁ : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d₁) (zero : H.Kills (m + 1) s d₁) :
    ∃ β, H.Class m s d₁ β := by
  obtain ⟨B, hB⟩ : ∃ B, B = S^[m] H.val := ⟨_, rfl⟩
  have SB : ∀ x y, (d₁ : ℤ) ≤ H.depth y → |x| ≤ s * H.depth y → S B x y = 0 := by
    intro x y h₁ h₂
    have := zero x y h₁ h₂
    rwa [Function.iterate_succ_apply', ← hB] at this
  have relB : ∀ x y, 1 ≤ H.depth y → Rel B x y := fun x y hy => by
    rw [hB]
    exact rel_iterate_S m x fun a _ _ => H.rel_val hy a
  have wide : ∀ y, (d₁ : ℤ) ≤ H.depth y → (4 : ℤ) ≤ s * H.depth y := fun y hy =>
    mul_le_mul (show (2 : ℤ) ≤ s by exact_mod_cast hs) (show (2 : ℤ) ≤ H.depth y by omega)
      (by norm_num) (Int.natCast_nonneg _)
  -- period three in the rows
  have row : ∀ y, (d₁ : ℤ) ≤ H.depth y → ∀ x, |x| ≤ s * H.depth y → B x y = B (x % 3) y := by
    intro y hy
    have hW := wide y hy
    have three : ∀ x, |x| ≤ s * H.depth y → |x + 1| ≤ s * H.depth y → B (x + 3) y = B x y :=
      fun x h₁ h₂ => add_three_of_S_eq_zero (SB x y hy h₁) (SB (x + 1) y hy h₂)
    have up : ∀ t : ℕ, ∀ r : ℤ, 0 ≤ r → r < 3 → |r + 3 * t| ≤ s * H.depth y →
        B (r + 3 * t) y = B r y := by
      intro t
      induction t with
      | zero => intro r _ _ _; simp
      | succ t ih =>
        intro r h₀ h₃ h
        push_cast at h
        rw [abs_le] at h
        rw [show r + 3 * ((t + 1 : ℕ) : ℤ) = r + 3 * t + 3 by push_cast; ring,
          three _ (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)]
        exact ih r h₀ h₃ (abs_le.2 ⟨by omega, by omega⟩)
    have down : ∀ t : ℕ, ∀ r : ℤ, 0 ≤ r → r < 3 → |r - 3 * t| ≤ s * H.depth y →
        B (r - 3 * t) y = B r y := by
      intro t
      induction t with
      | zero => intro r _ _ _; simp
      | succ t ih =>
        intro r h₀ h₃ h
        push_cast at h
        rw [abs_le] at h
        have e := three (r - 3 * ((t + 1 : ℕ) : ℤ)) (abs_le.2 ⟨by push_cast; omega, by
          push_cast; omega⟩) (abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩)
        rw [show r - 3 * ((t + 1 : ℕ) : ℤ) + 3 = r - 3 * t by push_cast; ring] at e
        rw [← e]
        exact ih r h₀ h₃ (abs_le.2 ⟨by omega, by omega⟩)
    intro x hx
    obtain ⟨r, hr⟩ : ∃ r, r = x % 3 := ⟨_, rfl⟩
    have e : r + 3 * (x / 3) = x := hr ▸ Int.emod_add_mul_ediv x 3
    rw [← hr]
    obtain ⟨t, ht | ht⟩ := (x / 3).eq_nat_or_neg
    · rw [ht] at e
      rw [← e] at hx ⊢
      exact up t r (by omega) (by omega) hx
    · rw [ht, mul_neg, ← sub_eq_add_neg] at e
      rw [← e] at hx ⊢
      exact down t r (by omega) (by omega) hx
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = H.depth d₁ := ⟨_, rfl⟩
  have dy₁ : H.depth y₁ = d₁ := by rw [hy₁, H.depth_depth]
  obtain ⟨β, hβ⟩ : ∃ β : ℤ → ℤ, β = fun c => B ((c - 2 * y₁) % 3) y₁ := ⟨_, rfl⟩
  have cong : ∀ a b : ℤ, a % 3 = b % 3 → β a = β b := by
    intro a b h
    rw [hβ]
    show B ((a - 2 * y₁) % 3) y₁ = B ((b - 2 * y₁) % 3) y₁
    rw [show (a - 2 * y₁) % 3 = (b - 2 * y₁) % 3 by omega]
  -- from a row to the next one
  have rows : ∀ n : ℕ, ∀ r : ℤ, 0 ≤ r → r < 3 →
      B r (H.depth (d₁ + n)) = β (r + 2 * H.depth (d₁ + n)) := by
    intro n
    induction n with
    | zero =>
      intro r h₀ h₃
      rw [Nat.cast_zero, add_zero, ← hy₁, hβ]
      show B r y₁ = B ((r + 2 * y₁ - 2 * y₁) % 3) y₁
      rw [show (r + 2 * y₁ - 2 * y₁) % 3 = r by omega]
    | succ n ih =>
      intro r h₀ h₃
      obtain ⟨y, hy⟩ : ∃ y, y = H.depth (d₁ + n) := ⟨_, rfl⟩
      have dy : H.depth y = d₁ + n := by rw [hy, H.depth_depth]
      have hW := wide y (by omega)
      rw [← hy] at ih
      by_cases hR : H.R = T.Q
      · have e : ∀ y, H.depth y = y := fun y => ite_eq_left hR
        have yy := e y
        rw [show H.depth ((d₁ : ℤ) + ((n + 1 : ℕ) : ℤ)) = y + 1 by rw [e]; push_cast; omega,
          up_of_S_eq_zero (relB r y (by omega))
            (SB r y (by omega) (abs_le.2 ⟨by omega, by omega⟩)),
          row y (by omega) (r + 2) (abs_le.2 ⟨by omega, by omega⟩), ih _ (by omega) (by omega)]
        exact cong _ _ (by omega)
      · have e : ∀ y, H.depth y = -y := fun y => ite_eq_right hR
        have yy := e y
        have dy' : H.depth (y - 1) = H.depth y + 1 := by rw [e, e]; ring
        have hW' := wide (y - 1) (by omega)
        have step := up_of_S_eq_zero (relB (r - 2) (y - 1) (by omega))
          (SB (r - 2) (y - 1) (by omega) (abs_le.2 ⟨by omega, by omega⟩))
        rw [sub_add_cancel, sub_add_cancel] at step
        rw [show H.depth ((d₁ : ℤ) + ((n + 1 : ℕ) : ℤ)) = y - 1 by rw [e]; push_cast; omega,
          ← step, row y (by omega) (r - 2) (abs_le.2 ⟨by omega, by omega⟩),
          ih _ (by omega) (by omega)]
        exact cong _ _ (by omega)
  have all : ∀ x y : ℤ, (d₁ : ℤ) ≤ H.depth y → |x| ≤ s * H.depth y → B x y = β (x + 2 * y) := by
    intro x y h₁ h₂
    obtain ⟨n, hn⟩ := Int.le.dest h₁
    have ey : y = H.depth (d₁ + n) := by rw [hn, H.depth_depth]
    rw [row y h₁ x h₂, ey, rows n (x % 3) (by omega) (by omega)]
    exact cong _ _ (by omega)
  refine ⟨β, cong, fun c => ?_, hB ▸ all⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (c - 2 * y₁) % 3 := ⟨_, rfl⟩
  have hW := wide y₁ (by omega)
  have zero' := SB r y₁ (by omega) (abs_le.2 ⟨by omega, by omega⟩)
  unfold S at zero'
  rw [all r y₁ (by omega) (abs_le.2 ⟨by omega, by omega⟩),
    all (r + 1) y₁ (by omega) (abs_le.2 ⟨by omega, by omega⟩),
    all (r + 2) y₁ (by omega) (abs_le.2 ⟨by omega, by omega⟩)] at zero'
  rw [cong c (r + 2 * y₁) (by omega), cong (c + 1) (r + 1 + 2 * y₁) (by omega),
    cong (c + 2) (r + 2 + 2 * y₁) (by omega)]
  exact zero'

end HalfPlane
end Tiling
end Repeats
