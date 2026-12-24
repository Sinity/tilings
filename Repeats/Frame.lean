module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Frames: triangles seen from a corner

We work in oblique coordinates, so the plane is `ℝ × ℝ` and the six unit vectors of the triangular
grid are `u 0 = (1, 0)`, `u 1 = (0, 1)`, `u 2 = (-1, 1)`, and their negatives. A *frame* is a point
`v`, a direction `d` and a sense of rotation. With a size `n` it describes the triangle with corner
`v`, one side along `u d` and the other side at `v` along the neighbouring direction. Every triangle
has six frames, one for each corner and each side at this corner.
-/

@[expose] public section

namespace Repeats

/-- First coordinates of the six directions. -/
def ux : ZMod 6 → ℤ := ![1, 0, -1, -1, 0, 1]

/-- Second coordinates of the six directions. -/
def uy : ZMod 6 → ℤ := ![0, 1, 1, 0, -1, -1]

/-- The six directions of the triangular grid, in oblique coordinates. -/
def u (d : ZMod 6) : ℝ × ℝ := (ux d, uy d)

/-- A sense of rotation as a step between directions. -/
def sg (c : Bool) : ZMod 6 := if c then 1 else -1

/-- A corner `v`, a direction `d` of a side, and the side `c` on which the triangle lies. -/
@[ext] structure Frame where
  v : ℝ × ℝ
  d : ZMod 6
  c : Bool

/-- `x` has barycentric coordinates `a`, `b`, `c` in the triangle of size `n` at `F`: it is reached
from the corner by `a` along the first side and `b` along the second one. -/
def Bary (F : Frame) (n : ℝ) (x : ℝ × ℝ) (a b c : ℝ) : Prop :=
  a + b + c = n ∧ x = F.v + a • u F.d + b • u (F.d + sg F.c)

/-- `x` lies in the closed triangle of size `n` at `F`. -/
def Covers (F : Frame) (n : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ a b c, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ Bary F n x a b c

/-- `x` lies in the open triangle of size `n` at `F`. -/
def Inner (F : Frame) (n : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ Bary F n x a b c

namespace Frame

/-- The same corner, the other side. -/
def flip (F : Frame) : Frame := ⟨F.v, F.d + sg F.c, !F.c⟩

/-- Walk along the side and go on to the next side of the triangle. -/
def turn (F : Frame) (n : ℝ) : Frame := ⟨F.v + n • u F.d, F.d + 2 * sg F.c, F.c⟩

/-- The frame on the other side of the line. -/
def opp (F : Frame) : Frame := ⟨F.v, F.d, !F.c⟩

/-- The same side, seen from its other end. -/
def rev (F : Frame) (n : ℝ) : Frame := (F.turn n).flip

/-- Move the corner by `n` along the side. -/
def adv (F : Frame) (n : ℝ) : Frame := ⟨F.v + n • u F.d, F.d, F.c⟩

end Frame

/-! ### Relations between the directions -/

theorem u_two (d : ZMod 6) (c : Bool) : u (d + 2 * sg c) = u (d + sg c) - u d := by
  have h₁ : ∀ d c, ux (d + 2 * sg c) = ux (d + sg c) - ux d := by decide +kernel
  have h₂ : ∀ d c, uy (d + 2 * sg c) = uy (d + sg c) - uy d := by decide +kernel
  ext <;> simp [u, h₁, h₂]

theorem u_three (d : ZMod 6) (c : Bool) : u (d + 2 * sg c + sg c) = -u d := by
  have h₁ : ∀ d c, ux (d + 2 * sg c + sg c) = -ux d := by decide +kernel
  have h₂ : ∀ d c, uy (d + 2 * sg c + sg c) = -uy d := by decide +kernel
  ext <;> simp [u, h₁, h₂]

/-- The determinant of two directions. -/
def det (d e : ZMod 6) : ℤ := ux d * uy e - uy d * ux e

theorem det_sq (d : ZMod 6) (c : Bool) : det d (d + sg c) * det d (d + sg c) = 1 := by
  revert d c; decide +kernel

/-- Two neighbouring directions form a basis: coordinates exist. -/
theorem exists_coord (d : ZMod 6) (c : Bool) (x : ℝ × ℝ) :
    ∃ a b : ℝ, x = a • u d + b • u (d + sg c) := by
  have h : (det d (d + sg c) : ℝ) * det d (d + sg c) = 1 := by exact_mod_cast det_sq d c
  refine ⟨det d (d + sg c) * (x.1 * uy (d + sg c) - x.2 * ux (d + sg c)),
    det d (d + sg c) * (ux d * x.2 - uy d * x.1), ?_⟩
  simp only [det, Int.cast_sub, Int.cast_mul] at h ⊢
  ext <;> simp only [u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -x.1 * h
  · linear_combination -x.2 * h

/-- Two neighbouring directions form a basis: coordinates are unique. -/
theorem coord_unique {d : ZMod 6} {c : Bool} {a b a' b' : ℝ}
    (e : a • u d + b • u (d + sg c) = a' • u d + b' • u (d + sg c)) : a = a' ∧ b = b' := by
  have h : (det d (d + sg c) : ℝ) * det d (d + sg c) = 1 := by exact_mod_cast det_sq d c
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  simp only [u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  have ha : (a - a') * (det d (d + sg c) : ℝ) = 0 := by
    simp only [det, Int.cast_sub, Int.cast_mul]
    linear_combination uy (d + sg c) * h₁ - ux (d + sg c) * h₂
  have hb : (b - b') * (det d (d + sg c) : ℝ) = 0 := by
    simp only [det, Int.cast_sub, Int.cast_mul]
    linear_combination ux d * h₂ - uy d * h₁
  have h0 : (det d (d + sg c) : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one h
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 ha).resolve_right h0),
    sub_eq_zero.1 ((mul_eq_zero.1 hb).resolve_right h0)⟩

/-! ### The symmetries of a triangle -/

variable {F : Frame} {n : ℝ} {x : ℝ × ℝ} {a b c a' b' c' : ℝ}

theorem Bary.flip (h : Bary F n x a b c) : Bary F.flip n x b a c := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨by linarith, ?_⟩
  have e : F.d + sg F.c + sg (!F.c) = F.d := by cases F.c <;> simp [sg]
  simp only [Frame.flip, e, h₂]
  module

theorem Bary.turn (h : Bary F n x a b c) : Bary (F.turn n) n x b c a := by
  obtain ⟨rfl, h₂⟩ := h
  refine ⟨by ring, ?_⟩
  simp only [Frame.turn, u_two, u_three, h₂]
  module

theorem Bary.unique (h : Bary F n x a b c) (h' : Bary F n x a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₁', h₂'⟩ := h'
  obtain ⟨e, e'⟩ := coord_unique (d := F.d) (c := F.c) (a := a) (b := b) (a' := a') (b' := b')
    (by rw [h₂, add_assoc, add_assoc] at h₂'; exact add_left_cancel h₂')
  exact ⟨e, e', by linarith⟩

theorem exists_bary (F : Frame) (n : ℝ) (x : ℝ × ℝ) : ∃ a b c, Bary F n x a b c := by
  obtain ⟨a, b, h⟩ := exists_coord F.d F.c (x - F.v)
  exact ⟨a, b, n - a - b, by ring, by rw [add_assoc, ← h]; abel⟩

theorem flip_flip (F : Frame) : F.flip.flip = F := by
  obtain ⟨v, d, c⟩ := F
  cases c <;> simp [Frame.flip, sg]

theorem opp_opp (F : Frame) : F.opp.opp = F := by
  simp [Frame.opp]

theorem turn_turn_turn (F : Frame) (n : ℝ) : ((F.turn n).turn n).turn n = F := by
  have h : ∀ (d : ZMod 6) (c : Bool), d + 2 * sg c + 2 * sg c + 2 * sg c = d := by decide +kernel
  have e : F.d + 2 * sg F.c + 2 * sg F.c = F.d + 2 * sg F.c + sg F.c + sg F.c := by ring
  ext1
  · simp only [Frame.turn, u_two, u_three]
    module
  · simp only [Frame.turn, h]
  · rfl

theorem turn_flip (F : Frame) (n : ℝ) : F.flip.turn n = ((F.turn n).turn n).flip := by
  have h : ∀ (d : ZMod 6) (c : Bool),
    d + sg c + 2 * sg (!c) = d + 2 * sg c + 2 * sg c + sg c := by decide +kernel
  ext1
  · simp only [Frame.turn, Frame.flip, u_two]
    module
  · simp only [Frame.turn, Frame.flip, h]
  · rfl

/-- The six frames of the triangle of size `n` at `F`. -/
def flags (F : Frame) (n : ℝ) : Set Frame :=
  {F, F.turn n, (F.turn n).turn n, F.flip, (F.turn n).flip, ((F.turn n).turn n).flip}

theorem flags_finite (F : Frame) (n : ℝ) : (flags F n).Finite := by
  simp [flags]

theorem self_mem_flags (F : Frame) (n : ℝ) : F ∈ flags F n := by simp [flags]

theorem flip_mem_flags {G : Frame} (h : G ∈ flags F n) : G.flip ∈ flags F n := by
  simp only [flags, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flip_flip]

theorem turn_mem_flags {G : Frame} (h : G ∈ flags F n) : G.turn n ∈ flags F n := by
  simp only [flags, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [turn_turn_turn, turn_flip]

/-- All six frames describe the same closed and the same open triangle. -/
theorem same_triangle {G : Frame} (h : G ∈ flags F n) (x : ℝ × ℝ) :
    (Covers F n x → Covers G n x) ∧ (Inner F n x → Inner G n x) := by
  have t : ∀ F : Frame, (Covers F n x → Covers (F.turn n) n x) ∧
      (Inner F n x → Inner (F.turn n) n x) := fun F =>
    ⟨fun ⟨a, b, c, ha, hb, hc, h⟩ => ⟨b, c, a, hb, hc, ha, h.turn⟩,
      fun ⟨a, b, c, ha, hb, hc, h⟩ => ⟨b, c, a, hb, hc, ha, h.turn⟩⟩
  have f : ∀ F : Frame, (Covers F n x → Covers F.flip n x) ∧ (Inner F n x → Inner F.flip n x) :=
    fun F => ⟨fun ⟨a, b, c, ha, hb, hc, h⟩ => ⟨b, a, c, hb, ha, hc, h.flip⟩,
      fun ⟨a, b, c, ha, hb, hc, h⟩ => ⟨b, a, c, hb, ha, hc, h.flip⟩⟩
  simp only [flags, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  constructor <;> intro hx <;> rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx
  · exact (t _).1 hx
  · exact (t _).1 ((t _).1 hx)
  · exact (f _).1 hx
  · exact (f _).1 ((t _).1 hx)
  · exact (f _).1 ((t _).1 ((t _).1 hx))
  · exact hx
  · exact (t _).2 hx
  · exact (t _).2 ((t _).2 hx)
  · exact (f _).2 hx
  · exact (f _).2 ((t _).2 hx)
  · exact (f _).2 ((t _).2 ((t _).2 hx))

theorem mem_flags_symm {G : Frame} (h : G ∈ flags F n) : F ∈ flags G n := by
  simp only [flags, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [turn_turn_turn, turn_flip, flip_flip]

end Repeats
