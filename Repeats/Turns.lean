module

public import Repeats.Half
import Mathlib.Tactic.Ring

/-!
# The half-plane: turns

The permutation `s` turns a triangle by a third. If it maps a flag of the half-plane to another
flag of the half-plane, it maps the flags around them to each other, turning the lattice by a third
around some centre (`turn_add`). Next to the centre this is impossible. So a triangle has only one
flag in a part of the half-plane that contains the centres of its turns (`tile_injective`), for
instance in a cone of 120° (`tile_injective_of_cone`).
-/

@[expose] public section

namespace Repeats
namespace Tiling
open Flags
variable {ι : Type*} {T : Tiling ι}

/-! ### Turning the translations -/

theorem s_P (F : T.Flags) : T.s (T.P F) = T.Q⁻¹ (T.s F) := by
  have h := P_s_inv (T.s F)
  rw [show T.s⁻¹ (T.s F) = F by simp] at h
  rw [h]
  simp

theorem s_P_inv (F : T.Flags) : T.s (T.P⁻¹ F) = T.Q (T.s F) := by
  have h := s_P (T.P⁻¹ F)
  rw [show T.P (T.P⁻¹ F) = F by simp] at h
  rw [h]
  simp

theorem s_Q {F : T.Flags} (h : T.Clean F) (h' : T.Clean (T.P F)) :
    T.s (T.Q F) = T.P (T.Q⁻¹ (T.s F)) := by
  have e := t_s h'
  rw [t_eq, ← comm_dir (R := T.Q) (Or.inl rfl) F h, s_P, Equiv.Perm.inv_eq_iff_eq] at e
  rw [e]
  simp

theorem s_Q_inv {F : T.Flags} (h : T.Clean (T.Q⁻¹ F)) (h' : T.Clean (T.P (T.Q⁻¹ F))) :
    T.s (T.Q⁻¹ F) = T.Q (T.P⁻¹ (T.s F)) := by
  have e := s_Q h h'
  rw [show T.Q (T.Q⁻¹ F) = F by simp] at e
  rw [e]
  simp

namespace HalfPlane
variable (H : T.HalfPlane) {x₁ y₁ x₂ y₂ : ℤ}

/-! ### Turning the neighbours -/

theorem turn_right (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (d : 1 ≤ H.depth (y₂ - 1)) :
    T.s (H.pos (x₁ + 1) y₁) = H.pos x₂ (y₂ - 1) := by
  rw [← H.P_pos, s_P, h, H.Q_inv_pos d]

theorem turn_left (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (d : 1 ≤ H.depth y₂) :
    T.s (H.pos (x₁ - 1) y₁) = H.pos x₂ (y₂ + 1) := by
  rw [← H.P_inv_pos, s_P_inv, h, H.Q_pos d]

theorem turn_up (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (d₁ : 1 ≤ H.depth y₁)
    (d₂ : 1 ≤ H.depth (y₂ - 1)) : T.s (H.pos x₁ (y₁ + 1)) = H.pos (x₂ + 1) (y₂ - 1) := by
  rw [← H.Q_pos d₁, s_Q (F := H.pos x₁ y₁) (H.clean_pos _ _) (by rw [P_pos]; exact H.clean_pos _ _),
    h, H.Q_inv_pos d₂, P_pos]

theorem turn_down (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (d₁ : 1 ≤ H.depth (y₁ - 1))
    (d₂ : 1 ≤ H.depth y₂) : T.s (H.pos x₁ (y₁ - 1)) = H.pos (x₂ - 1) (y₂ + 1) := by
  rw [← H.Q_inv_pos d₁, s_Q_inv (F := H.pos x₁ y₁) (by rw [H.Q_inv_pos d₁]; exact H.clean_pos _ _)
    (by rw [H.Q_inv_pos d₁, P_pos]; exact H.clean_pos _ _), h, P_inv_pos, H.Q_pos d₂]

/-- A step in the third direction of the lattice leaves the row of the image. -/
theorem turn_diag_up (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (d₁ : 1 ≤ H.depth y₁)
    (d₂ : 1 ≤ H.depth y₂) : T.s (H.pos (x₁ - 1) (y₁ + 1)) = H.pos (x₂ + 1) y₂ := by
  have e := H.turn_up (H.turn_left h d₂) d₁ (by rwa [add_sub_cancel_right])
  rwa [add_sub_cancel_right] at e

theorem turn_diag_down (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (d₁ : 1 ≤ H.depth (y₁ - 1))
    (d₂ : 1 ≤ H.depth y₂) : T.s (H.pos (x₁ + 1) (y₁ - 1)) = H.pos (x₂ - 1) y₂ := by
  have e := H.turn_right (H.turn_down h d₁ d₂) (by rwa [add_sub_cancel_right])
  rwa [add_sub_cancel_right] at e

/-! ### Turning the lattice -/

theorem turn_right_n (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (n : ℕ)
    (d : ∀ i : ℕ, i < n → 1 ≤ H.depth (y₂ - i - 1)) :
    T.s (H.pos (x₁ + n) y₁) = H.pos x₂ (y₂ - n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    push_cast
    rw [← add_assoc, ← sub_sub]
    exact H.turn_right (ih fun i hi => d i (by omega)) (d n (by omega))

theorem turn_left_n (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (n : ℕ)
    (d : ∀ i : ℕ, i < n → 1 ≤ H.depth (y₂ + i)) :
    T.s (H.pos (x₁ - n) y₁) = H.pos x₂ (y₂ + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    push_cast
    rw [← sub_sub, ← add_assoc]
    exact H.turn_left (ih fun i hi => d i (by omega)) (d n (by omega))

theorem turn_diag_up_n (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (n : ℕ)
    (d₁ : ∀ i : ℕ, i < n → 1 ≤ H.depth (y₁ + i)) (d₂ : 1 ≤ H.depth y₂) :
    T.s (H.pos (x₁ - n) (y₁ + n)) = H.pos (x₂ + n) y₂ := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    push_cast
    rw [← sub_sub, ← add_assoc, ← add_assoc]
    exact H.turn_diag_up (ih fun i hi => d₁ i (by omega)) (d₁ n (by omega)) d₂

theorem turn_diag_down_n (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (n : ℕ)
    (d₁ : ∀ i : ℕ, i < n → 1 ≤ H.depth (y₁ - i - 1)) (d₂ : 1 ≤ H.depth y₂) :
    T.s (H.pos (x₁ + n) (y₁ - n)) = H.pos (x₂ - n) y₂ := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    push_cast
    rw [← add_assoc, ← sub_sub, ← sub_sub]
    exact H.turn_diag_down (ih fun i hi => d₁ i (by omega)) (d₁ n (by omega)) d₂

/-- **The turn of the lattice**: `(a, b) ↦ (b, -a - b)`. The rows between the first flag and its
translate, and between the images of the two, have to lie in the half-plane. -/
theorem turn_add (h : T.s (H.pos x₁ y₁) = H.pos x₂ y₂) (a b : ℤ)
    (d₁ : ∀ y, min y₁ (y₁ + b) ≤ y → y ≤ max y₁ (y₁ + b) → 1 ≤ H.depth y)
    (d₂ : ∀ y, min y₂ (y₂ - a - b) ≤ y → y ≤ max y₂ (y₂ - a - b) → 1 ≤ H.depth y) :
    T.s (H.pos (x₁ + a) (y₁ + b)) = H.pos (x₂ + b) (y₂ - a - b) := by
  -- first along the row, then in the third direction
  have hx : T.s (H.pos (x₁ + (a + b)) y₁) = H.pos x₂ (y₂ - (a + b)) := by
    obtain ⟨n, e | e⟩ := (a + b).eq_nat_or_neg
    · rw [e]
      exact H.turn_right_n h n fun i hi => d₂ _ (by omega) (by omega)
    · rw [e, ← sub_eq_add_neg, sub_neg_eq_add]
      exact H.turn_left_n h n fun i hi => d₂ _ (by omega) (by omega)
  have d₃ : 1 ≤ H.depth (y₂ - (a + b)) := d₂ _ (by omega) (by omega)
  obtain ⟨m, rfl | rfl⟩ := b.eq_nat_or_neg
  · have e := H.turn_diag_up_n hx m (fun i hi => d₁ _ (by omega) (by omega)) d₃
    rw [show x₁ + (a + (m : ℤ)) - m = x₁ + a by ring,
      show y₂ - (a + (m : ℤ)) = y₂ - a - m by ring] at e
    exact e
  · have e := H.turn_diag_down_n hx m (fun i hi => d₁ _ (by omega) (by omega)) d₃
    rw [show x₁ + (a + -(m : ℤ)) + m = x₁ + a by ring, show y₁ - (m : ℤ) = y₁ + -m by ring,
      show x₂ - (m : ℤ) = x₂ + -m by ring,
      show y₂ - (a + -(m : ℤ)) = y₂ - a - -m by ring] at e
    exact e

/-! ### No turn around a centre in the half-plane -/

/-- No turn maps a flag of the half-plane to another one if its centre lies in the half-plane. The
centre lies next to the row `(2 y₁ + y₂ - (x₂ - x₁)) / 3`. -/
theorem s_pos_ne (h₁ : 1 ≤ H.depth y₁) (h₂ : 1 ≤ H.depth y₂)
    (h₃ : 3 ≤ H.depth ((2 * y₁ + y₂ - (x₂ - x₁)) / 3)) : T.s (H.pos x₁ y₁) ≠ H.pos x₂ y₂ := by
  intro h
  obtain ⟨a, ha⟩ : ∃ a, a = (2 * (x₂ - x₁) + (y₂ - y₁)) / 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a - (x₂ - x₁) := ⟨_, rfl⟩
  rw [show (2 * y₁ + y₂ - (x₂ - x₁)) / 3 = y₁ + b by omega] at h₃
  have near : ∀ y : ℤ, y₁ + b ≤ y → y ≤ y₁ + b + 2 → 1 ≤ H.depth y := fun y hy hy' => by
    have := H.le_depth (y := y₁ + b) (b := y) (n := 2) (abs_le.2 ⟨by omega, by omega⟩)
    omega
  have d₀ : 1 ≤ H.depth (y₁ + b) := near _ le_rfl (by omega)
  have key := H.turn_add h a b (fun y hy hy' => H.depth_between h₁ d₀ hy hy')
    fun y hy hy' => H.depth_between h₂ (near _ (by omega) (by omega)) hy hy'
  have cases : y₂ - a - b = y₁ + b ∨ y₂ - a - b = y₁ + b + 1 ∨ y₂ - a - b = y₁ + b + 1 + 1 := by
    omega
  rw [show x₂ + b = x₁ + a by omega] at key
  have not : ∀ l : ZMod 3, l + 2 ≠ l ∧ l + 2 ≠ l + 2 + 2 := by decide +kernel
  rcases cases with e | e | e <;> rw [e] at key
  · -- the centre is a point of the lattice
    have l := congrArg Flags.line key
    rw [line_s] at l
    exact (not _).1 l
  · -- the centre is the middle of three places with the same triangle
    have key' := H.turn_up key d₀ (by rw [add_sub_cancel_right]; exact d₀)
    rw [add_sub_cancel_right] at key'
    have a₁ : (H.pos (x₁ + a) (y₁ + b + 1)).a = (H.pos (x₁ + a) (y₁ + b)).a := by rw [← key, a_s]
    have a₂ : (H.pos (x₁ + a + 1) (y₁ + b)).a = (H.pos (x₁ + a) (y₁ + b + 1)).a := by
      rw [← key', a_s]
    have sum := a_sum (H.clean_pos (x₁ + a) (y₁ + b))
    rw [H.P_pos, H.Q_pos d₀, a₂, a₁] at sum
    have side := T.one_le (H.pos (x₁ + a) (y₁ + b)).tile
    rw [← natAbs_a] at side
    omega
  · -- the centre is the middle of three places on lines of different directions
    have l₁ := line_Q (H.clean_pos (x₁ + a) (y₁ + b))
    have l₂ := line_Q (H.clean_pos (x₁ + a) (y₁ + b + 1))
    rw [H.Q_pos d₀] at l₁
    rw [H.Q_pos (y := y₁ + b + 1) (near _ (by omega) (by omega))] at l₂
    have l := congrArg Flags.line key
    rw [line_s, l₂, l₁] at l
    exact (not _).2 l

/-- **A triangle has only one flag in a part of the half-plane that contains the centres of its
turns.** -/
theorem tile_injective (h₁ : 1 ≤ H.depth y₁) (h₂ : 1 ≤ H.depth y₂)
    (c : 3 ≤ H.depth ((2 * y₁ + y₂ - (x₂ - x₁)) / 3))
    (c' : 3 ≤ H.depth ((2 * y₂ + y₁ - (x₁ - x₂)) / 3))
    (e : (H.pos x₁ y₁).tile = (H.pos x₂ y₂).tile) : x₁ = x₂ ∧ y₁ = y₂ := by
  rcases eq_of_tile_eq e with h | h | h
  · exact H.pos_injective (by omega) (by omega) h.symm
  · exact absurd h.symm (H.s_pos_ne h₁ h₂ c)
  · exact absurd (show T.s (H.pos x₂ y₂) = H.pos x₁ y₁ by rw [h, s_three]) (H.s_pos_ne h₂ h₁ c')

/-- Deep in the half-plane, flags that are near each other belong to different triangles. -/
theorem tile_injective_of_near {N : ℤ} (hx : |x₂ - x₁| ≤ N) (hy : |y₂ - y₁| ≤ N)
    (deep : ∀ y, |y - y₁| ≤ N → 3 ≤ H.depth y)
    (e : (H.pos x₁ y₁).tile = (H.pos x₂ y₂).tile) : x₁ = x₂ ∧ y₁ = y₂ := by
  rw [abs_le] at hx hy
  have d₁ := deep y₁ (abs_le.2 ⟨by omega, by omega⟩)
  have d₂ := deep y₂ (abs_le.2 ⟨by omega, by omega⟩)
  exact H.tile_injective (by omega) (by omega) (deep _ (abs_le.2 ⟨by omega, by omega⟩))
    (deep _ (abs_le.2 ⟨by omega, by omega⟩)) e

/-- In the cone `5 ≤ depth (2 y + x)`, `4 ≤ depth (y - x)` all flags belong to different triangles:
the centres of all turns between its places lie in the half-plane. -/
theorem tile_injective_of_cone (h₁ : 5 ≤ H.depth (2 * y₁ + x₁)) (h₁' : 4 ≤ H.depth (y₁ - x₁))
    (h₂ : 5 ≤ H.depth (2 * y₂ + x₂)) (h₂' : 4 ≤ H.depth (y₂ - x₂))
    (e : (H.pos x₁ y₁).tile = (H.pos x₂ y₂).tile) : x₁ = x₂ ∧ y₁ = y₂ := by
  refine H.tile_injective ?_ ?_ ?_ ?_ e <;>
  · unfold depth at h₁ h₁' h₂ h₂' ⊢
    split_ifs at h₁ h₁' h₂ h₂' ⊢ <;> omega

end HalfPlane
end Tiling
end Repeats
