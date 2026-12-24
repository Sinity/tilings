module

public import Repeats.Segments
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# The flags of a tiling and two permutations

A *flag* is a triangle with one of its sides, directed so that the triangle lies to its left. The
permutation `s` goes to the next side of the triangle, and `t` rotates around the start of the side
to the next triangle with a corner there. We have `s ^ 3 = 1`, and `t ^ 3 = 1` except at the points
where six triangles meet. The permutation `r = s⁻¹ t` goes to the next triangle around a segment, so
`r ^ 3 = 1` on regular segments. These are the relations of the rotation group of the triangular
lattice. Its translations are `P = s⁻¹ r` and `Q = s r⁻¹`. If finitely many sides are shared, `P`
and `Q` commute apart from finitely many flags.

The *signed side* `a` is the side of the triangle, with a minus sign if it points down. On a regular
segment the three signed sides have sum zero, that is, `a F + a (P F) + a (Q F) = 0`.
-/

@[expose] public section

namespace Repeats
namespace Tiling
variable {ι : Type*} {T : Tiling ι} {i j : ι}

/-- Triangles with a directed side, the triangle to the left. -/
def Flags (T : Tiling ι) : Type := {F : Frame // T.Occ F ∧ F.c = true}

namespace Flags
variable {F G : T.Flags}

/-- The point where the side starts. -/
def pt (F : T.Flags) : ℝ × ℝ := F.1.v

/-- The direction of the side. -/
def dir (F : T.Flags) : ZMod 6 := F.1.d

/-- The triangle. -/
noncomputable def tile (F : T.Flags) : ι := F.2.1.choose

theorem flag_tile (F : T.Flags) : T.Flag F.tile F.1 := F.2.1.choose_spec

theorem val_eq (F : T.Flags) : F.1 = ⟨F.pt, F.dir, true⟩ := by
  ext1
  · rfl
  · rfl
  · exact F.2.2

theorem flag (F : T.Flags) : T.Flag F.tile ⟨F.pt, F.dir, true⟩ := F.val_eq ▸ F.flag_tile

theorem ext' (h : F.pt = G.pt) (h' : F.dir = G.dir) : F = G :=
  Subtype.ext (by rw [F.val_eq, G.val_eq, h, h'])

/-- The flag with a given position. -/
def mk (p : ℝ × ℝ) (d : ZMod 6) (h : T.Occ ⟨p, d, true⟩) : T.Flags := ⟨⟨p, d, true⟩, h, rfl⟩

theorem tile_eq (h : T.Flag i F.1) : F.tile = i := F.flag_tile.unique h

theorem tile_mk {p : ℝ × ℝ} {d : ZMod 6} (h : T.Flag i ⟨p, d, true⟩) : (mk p d ⟨i, h⟩).tile = i :=
  tile_eq h

/-- The side length, as a real number. -/
noncomputable def len (F : T.Flags) : ℝ := T.side F.tile

/-! ### The next side -/

/-- The next side of the triangle. -/
noncomputable def next (F : T.Flags) : T.Flags := ⟨F.1.turn F.len, ⟨_, F.flag_tile.turn⟩, F.2.2⟩

theorem tile_next (F : T.Flags) : F.next.tile = F.tile := tile_eq F.flag_tile.turn

theorem len_next (F : T.Flags) : F.next.len = F.len := by rw [len, tile_next, len]

theorem next_three (F : T.Flags) : F.next.next.next = F := by
  apply Subtype.ext
  change ((F.1.turn F.len).turn F.next.len).turn F.next.next.len = F.1
  have e₁ : F.next.len = F.len := len_next F
  have e₂ : F.next.next.len = F.len := (len_next _).trans e₁
  rw [e₂, e₁, turn_turn_turn]

/-! ### The next triangle at a corner -/

theorem occ_or_occ (F : T.Flags) : T.Occ ⟨F.pt, F.dir - 1, true⟩ ∨
    ¬T.Occ ⟨F.pt, F.dir - 1, true⟩ ∧ T.Occ ⟨F.pt, F.dir + 2, true⟩ := by
  rcases vertex ⟨_, F.flag⟩ with H | ⟨τ, -, -, H⟩
  · exact .inl (H _)
  · have h₀ := (H F.dir).1 ⟨_, F.flag⟩
    rw [H, H]
    exact (by decide +kernel : ∀ τ d, ¬InHalf τ d →
      ¬InHalf τ (d - 1) ∨ ¬¬InHalf τ (d - 1) ∧ ¬InHalf τ (d + 2)) τ F.dir h₀

theorem occ_or_occ' (F : T.Flags) : T.Occ ⟨F.pt, F.dir + 1, true⟩ ∨
    ¬T.Occ ⟨F.pt, F.dir + 1, true⟩ ∧ T.Occ ⟨F.pt, F.dir - 2, true⟩ := by
  rcases vertex ⟨_, F.flag⟩ with H | ⟨τ, -, -, H⟩
  · exact .inl (H _)
  · have h₀ := (H F.dir).1 ⟨_, F.flag⟩
    rw [H, H]
    exact (by decide +kernel : ∀ τ d, ¬InHalf τ d →
      ¬InHalf τ (d + 1) ∨ ¬¬InHalf τ (d + 1) ∧ ¬InHalf τ (d - 2)) τ F.dir h₀

open scoped Classical in
/-- The next triangle at the corner, clockwise. -/
noncomputable def rotate (F : T.Flags) : T.Flags :=
  if h : T.Occ ⟨F.pt, F.dir - 1, true⟩ then mk _ _ h
  else mk _ _ (F.occ_or_occ.resolve_left h).2

open scoped Classical in
/-- The next triangle at the corner, counterclockwise. -/
noncomputable def rotateBack (F : T.Flags) : T.Flags :=
  if h : T.Occ ⟨F.pt, F.dir + 1, true⟩ then mk _ _ h
  else mk _ _ (F.occ_or_occ'.resolve_left h).2

theorem rotate_of_occ (h : T.Occ ⟨F.pt, F.dir - 1, true⟩) : F.rotate = mk _ _ h := dite_eq_left h

theorem rotate_of_not (h : ¬T.Occ ⟨F.pt, F.dir - 1, true⟩) :
    F.rotate = mk _ _ (F.occ_or_occ.resolve_left h).2 := dite_eq_right h

theorem pt_rotate (F : T.Flags) : F.rotate.pt = F.pt := by
  unfold rotate; split_ifs <;> rfl

theorem pt_rotateBack (F : T.Flags) : F.rotateBack.pt = F.pt := by
  unfold rotateBack; split_ifs <;> rfl

theorem dir_rotate (F : T.Flags) : F.rotate.dir = F.dir - 1 ∨ F.rotate.dir = F.dir + 2 := by
  unfold rotate; split_ifs
  · exact .inl rfl
  · exact .inr rfl

theorem dir_rotate_of_occ (h : T.Occ ⟨F.pt, F.dir - 1, true⟩) : F.rotate.dir = F.dir - 1 := by
  rw [rotate_of_occ h]; rfl

theorem dir_rotate_of_not (h : ¬T.Occ ⟨F.pt, F.dir - 1, true⟩) : F.rotate.dir = F.dir + 2 := by
  rw [rotate_of_not h]; rfl

theorem dir_rotateBack_of_occ (h : T.Occ ⟨F.pt, F.dir + 1, true⟩) :
    F.rotateBack.dir = F.dir + 1 := by
  rw [rotateBack, dite_eq_left h]; rfl

theorem dir_rotateBack_of_not (h : ¬T.Occ ⟨F.pt, F.dir + 1, true⟩) :
    F.rotateBack.dir = F.dir - 2 := by
  rw [rotateBack, dite_eq_right h]; rfl

/-- At a corner where not six triangles meet, the corners take three sectors in a row. -/
theorem occ_iff_of_not_six (h : ¬T.Six F.pt) :
    ∃ e, ∀ d, T.Occ ⟨F.pt, d, true⟩ ↔ d = e ∨ d = e + 1 ∨ d = e + 2 := by
  rcases vertex ⟨_, F.flag⟩ with H | ⟨τ, -, -, H⟩
  · refine absurd (fun G hG => ?_) h
    obtain ⟨i, hi⟩ := H G.sector
    exact ⟨i, flag_sector.2 (hG ▸ hi)⟩
  · exact ⟨τ + 3, fun d => (H d).trans ((by decide +kernel : ∀ τ d,
      ¬InHalf τ d ↔ d = τ + 3 ∨ d = τ + 3 + 1 ∨ d = τ + 3 + 2) τ d)⟩

theorem rotateBack_rotate (F : T.Flags) : F.rotate.rotateBack = F := by
  refine ext' (by rw [pt_rotateBack, pt_rotate]) ?_
  have hF : T.Occ ⟨F.pt, F.dir, true⟩ := ⟨_, F.flag⟩
  by_cases h : T.Occ ⟨F.pt, F.dir - 1, true⟩
  · have e := dir_rotate_of_occ h
    rw [dir_rotateBack_of_occ (by rwa [e, pt_rotate, sub_add_cancel]), e, sub_add_cancel]
  · have e := dir_rotate_of_not h
    rw [dir_rotateBack_of_not, e, add_sub_cancel_right]
    rw [e, pt_rotate]
    intro h₃
    rcases vertex hF with H | ⟨τ, -, -, H⟩
    · exact h (H _)
    · exact (by decide +kernel : ∀ τ d, ¬InHalf τ d → ¬¬InHalf τ (d - 1) →
        ¬InHalf τ (d + 2 + 1) → False) τ F.dir ((H _).1 hF) (mt (H _).2 h) ((H _).1 h₃)

theorem rotate_rotateBack (F : T.Flags) : F.rotateBack.rotate = F := by
  refine ext' (by rw [pt_rotate, pt_rotateBack]) ?_
  have hF : T.Occ ⟨F.pt, F.dir, true⟩ := ⟨_, F.flag⟩
  by_cases h : T.Occ ⟨F.pt, F.dir + 1, true⟩
  · have e := dir_rotateBack_of_occ h
    rw [dir_rotate_of_occ (by rwa [e, pt_rotateBack, add_sub_cancel_right]), e,
      add_sub_cancel_right]
  · have e := dir_rotateBack_of_not h
    rw [dir_rotate_of_not, e, sub_add_cancel]
    rw [e, pt_rotateBack]
    intro h₃
    rcases vertex hF with H | ⟨τ, -, -, H⟩
    · exact h (H _)
    · exact (by decide +kernel : ∀ τ d, ¬InHalf τ d → ¬¬InHalf τ (d + 1) →
        ¬InHalf τ (d - 2 - 1) → False) τ F.dir ((H _).1 hF) (mt (H _).2 h) ((H _).1 h₃)

end Flags

open Flags

/-- The next side of the same triangle. -/
noncomputable def s (T : Tiling ι) : Equiv.Perm T.Flags where
  toFun := next
  invFun F := F.next.next
  left_inv := next_three
  right_inv := next_three

/-- The next triangle at the same corner. -/
noncomputable def t (T : Tiling ι) : Equiv.Perm T.Flags where
  toFun := rotate
  invFun := rotateBack
  left_inv := rotateBack_rotate
  right_inv := rotate_rotateBack

/-- The next triangle around the same segment. -/
noncomputable def r (T : Tiling ι) : Equiv.Perm T.Flags := T.s⁻¹ * T.t

variable (F : T.Flags)

theorem s_three : T.s (T.s (T.s F)) = F := next_three F

theorem tile_s : (T.s F).tile = F.tile := tile_next F

theorem pt_t : (T.t F).pt = F.pt := pt_rotate F

theorem s_r : T.s (T.r F) = T.t F := by simp [r]

/-- `r` in terms of frames, at the end of a segment. -/
theorem r_of_occ {j : ι} (hj : T.Flag j F.1.opp) :
    (T.r F).1 = F.1.opp.rev (T.side j) := by
  have e : F.1.opp.flip = ⟨F.pt, F.dir - 1, true⟩ := by
    rw [F.val_eq]; simp [Frame.opp, Frame.flip, sg, sub_eq_add_neg]
  have h' : T.Flag j ⟨F.pt, F.dir - 1, true⟩ := e ▸ hj.flip
  have e₁ : T.t F = Flags.mk _ _ ⟨j, h'⟩ := rotate_of_occ ⟨j, h'⟩
  have e₂ : (T.r F) = (T.t F).next.next := rfl
  have e₃ : (T.t F).tile = j := by rw [e₁]; exact tile_mk h'
  rw [e₂]
  change ((T.t F).1.turn (T.t F).len).turn (T.t F).next.len = _
  rw [len_next, len, e₃, e₁]
  simp only [Flags.mk, ← e]
  rw [Frame.rev, turn_flip, turn_flip, turn_turn_turn]

/-- `r` in terms of frames, at a point inside a segment. -/
theorem r_of_not (h : ¬T.Occ F.1.opp) {j : ι} (hj : T.Flag j ⟨F.pt, F.dir + 3, false⟩) :
    (T.r F).1 = Frame.rev ⟨F.pt, F.dir + 3, false⟩ (T.side j) := by
  have e : Frame.flip ⟨F.pt, F.dir + 3, false⟩ = ⟨F.pt, F.dir + 2, true⟩ := by
    have : F.dir + 3 + -1 = F.dir + 2 := by ring
    simp [Frame.flip, sg, this]
  have e₀ : F.1.opp.flip = ⟨F.pt, F.dir - 1, true⟩ := by
    rw [F.val_eq]; simp [Frame.opp, Frame.flip, sg, sub_eq_add_neg]
  have h₀ : ¬T.Occ ⟨F.pt, F.dir - 1, true⟩ := by rwa [← e₀, occ_flip]
  have h' : T.Flag j ⟨F.pt, F.dir + 2, true⟩ := e ▸ hj.flip
  have e₁ : T.t F = Flags.mk _ _ ⟨j, h'⟩ := rotate_of_not h₀
  have e₂ : (T.r F) = (T.t F).next.next := rfl
  have e₃ : (T.t F).tile = j := by rw [e₁]; exact tile_mk h'
  rw [e₂]
  change ((T.t F).1.turn (T.t F).len).turn (T.t F).next.len = _
  rw [len_next, len, e₃, e₁]
  simp only [Flags.mk, ← e]
  rw [Frame.rev, turn_flip, turn_flip, turn_turn_turn]

/-! ### Signed sides, positions and directions -/

/-- The sign of a direction: triangles with a side in an even direction point up. -/
def eps : ZMod 6 → ℤ := ![1, -1, 1, -1, 1, -1]

namespace Flags

/-- The side of the triangle, negative if it points down. -/
noncomputable def a (F : T.Flags) : ℤ := eps F.dir * T.side F.tile

/-- The line of the side, one of three. -/
def line (F : T.Flags) : ZMod 3 := (F.dir.val : ZMod 3)

end Flags

/-- The unit vector on a line that the triangles pointing up use. -/
def w : ZMod 3 → ℝ × ℝ := ![(1, 0), (0, -1), (-1, 1)]

theorem dir_s : (T.s F).dir = F.dir + 2 := by
  change F.1.d + 2 * sg F.1.c = _
  rw [F.2.2]
  simp [sg, dir]

theorem a_s : (T.s F).a = F.a := by
  have h : ∀ d, eps (d + 2) = eps d := by decide +kernel
  rw [Flags.a, Flags.a, tile_s, dir_s, h]

theorem natAbs_a : F.a.natAbs = T.side F.tile := by
  have : ∀ d, (eps d).natAbs = 1 := by decide +kernel
  rw [Flags.a, Int.natAbs_mul, this, one_mul, Int.natAbs_natCast]

theorem line_s : (T.s F).line = F.line + 2 := by
  rw [Flags.line, Flags.line, dir_s]
  exact (by decide +kernel : ∀ d : ZMod 6, ((d + 2).val : ZMod 3) = d.val + 2) _

theorem line_t : (T.t F).line = F.line + 2 := by
  have h : ∀ d : ZMod 6, ((d + 2).val : ZMod 3) = d.val + 2 ∧
      ((d - 1).val : ZMod 3) = d.val + 2 := by decide +kernel
  rcases dir_rotate F with e | e
  · rw [Flags.line, Flags.line]
    change ((rotate F).dir.val : ZMod 3) = _
    rw [e, (h _).2]
  · rw [Flags.line, Flags.line]
    change ((rotate F).dir.val : ZMod 3) = _
    rw [e, (h _).1]

/-- A direction is a unit vector on its line, up to the sign. -/
theorem u_eq_smul_w (d : ZMod 6) : u d = (eps d : ℝ) • w (d.val : ZMod 3) := by
  have : ∀ d : ZMod 6, (ux d, uy d) = (eps d * (![1, 0, -1] : ZMod 3 → ℤ) (d.val : ZMod 3),
      eps d * (![0, -1, 1] : ZMod 3 → ℤ) (d.val : ZMod 3)) := by decide +kernel
  have h := this d
  simp only [Prod.mk.injEq] at h
  simp only [u, h.1, h.2, w]
  generalize (d.val : ZMod 3) = c
  revert c
  intro c
  fin_cases c <;> ext <;> simp

/-- The next corner of the triangle. -/
theorem pt_s : (T.s F).pt = F.pt + (F.a : ℝ) • w F.line := by
  change F.1.v + F.len • u F.1.d = _
  rw [u_eq_smul_w]
  simp only [Flags.a, Flags.len, Int.cast_mul, Int.cast_natCast, smul_smul, Flags.line, Flags.dir,
    Flags.pt]
  rw [mul_comm]

/-! ### Regular segments -/

/-- Going round a regular segment: `r` has order three, the signed sides have sum zero, a side that
continues at its start is the side of a short triangle, and the only corner inside a side is the one
in the middle of the segment. -/
structure Cycle (F : T.Flags) : Prop where
  r_three : T.r (T.r (T.r F)) = F
  sum : F.a + (T.r F).a + (T.r (T.r F)).a = 0
  half : ¬T.Occ F.1.opp → ∃ d, T.Half F.pt d (T.r (T.r F)).tile
  inside : ∀ q : ℝ, 0 < q → q < F.len → ∀ d, T.Occ ⟨F.pt + q • u F.dir, d, true⟩ →
    F.pt + q • u F.dir = (T.r F).pt

theorem u_add_three (d : ZMod 6) : u (d + 3) = -u d := by
  have h : ∀ d, ux (d + 3) = -ux d ∧ uy (d + 3) = -uy d := by decide +kernel
  ext <;> simp [u, h]

theorem InRegular.cycle {F : T.Flags} (h : T.InRegular F.tile F.1) : T.Cycle F := by
  -- it is enough to know the cycle, starting at the long triangle
  have finish : ∀ x y z : T.Flags, T.r x = y → T.r y = z → T.r z = x → x.a + y.a + z.a = 0 →
      T.Occ x.1.opp → T.Occ z.1.opp → (∃ d, T.Half y.pt d x.tile) →
      (∀ q : ℝ, 0 < q → q < x.len → ∀ d, T.Occ ⟨x.pt + q • u x.dir, d, true⟩ →
        x.pt + q • u x.dir = y.pt) →
      (∀ q : ℝ, 0 < q → q < y.len → ∀ d, ¬T.Occ ⟨y.pt + q • u y.dir, d, true⟩) →
      (∀ q : ℝ, 0 < q → q < z.len → ∀ d, ¬T.Occ ⟨z.pt + q • u z.dir, d, true⟩) →
      (F = x ∨ F = y ∨ F = z) → T.Cycle F := by
    rintro x y z h₁ h₂ h₃ h₄ h₅ h₆ h₇ kx ky kz (rfl | rfl | rfl)
    · exact ⟨by rw [h₁, h₂, h₃], by rw [h₁, h₂, h₄], fun h => absurd h₅ h, by rwa [h₁]⟩
    · exact ⟨by rw [h₂, h₃, h₁], by rw [h₂, h₃]; linarith, fun _ => by rwa [h₂, h₃],
        fun q h h' d hd => absurd hd (ky q h h' d)⟩
    · exact ⟨by rw [h₃, h₁, h₂], by rw [h₃, h₁]; linarith, fun h => absurd h₆ h,
        fun q h h' d hd => absurd hd (kz q h h' d)⟩
  obtain ⟨L, R, R', ⟨p, d, c⟩, ⟨hL, hR, hR', sum, -, -⟩, hF⟩ := h
  have e₃ : ∀ d : ZMod 6, d + 3 + 3 = d := by decide +kernel
  have hsign : ∀ d : ZMod 6, eps (d + 3) = -eps d := by decide +kernel
  have hsum : (T.side L : ℝ) = T.side R + T.side R' := by exact_mod_cast sum.symm
  have pos : ∀ l, (0 : ℝ) < T.side l := fun l => by exact_mod_cast T.one_le l
  have hlt : (T.side R : ℝ) < T.side L := by linarith [pos R']
  -- a point inside a side of the long triangle and of a short one is not a corner
  have both : ∀ {v : ℝ × ℝ} {i j : ι} {c : Bool}, T.Half v (if c then d else d + 3) i →
      T.Half v (if !c then d else d + 3) j → ∀ e, ¬T.Occ ⟨v, e, true⟩ := by
    intro v i j c h h' e
    rcases (by decide +kernel : ∀ d c e, InHalf (if c then d else d + 3) e ∨
      InHalf (if !c then d else d + 3) e) d c e with he | he
    · exact h.not_occ he
    · exact h'.not_occ he
  have empty₁ : ∀ q : ℝ, 0 < q → q < T.side R → ∀ e, ¬T.Occ ⟨p + q • u d, e, true⟩ :=
    fun q h h' => both (hL.half h (h'.trans hlt)) (hR.half h h')
  have empty₂ : ∀ q : ℝ, T.side R < q → q < T.side L → ∀ e, ¬T.Occ ⟨p + q • u d, e, true⟩ :=
    fun q h h' => both (hL.half ((pos R).trans h) h') (by
      have := hR'.half (a := q - T.side R) (by linarith) (by linarith)
      have e : p + (T.side R : ℝ) • u d + (q - T.side R) • u d = p + q • u d := by module
      cases c <;> simpa [Frame.adv, Frame.opp, e] using this)
  have hin := hL.inside (pos R) hlt
  have half := hL.half (pos R) hlt
  have hc := F.2.2
  have hrL := hL.rev
  have hrR := hR.rev
  have hrR' := hR'.rev
  have end_eq : p + (T.side R : ℝ) • u d + (T.side R' : ℝ) • u d = p + (T.side L : ℝ) • u d := by
    rw [hsum]; module
  simp only [Frame.opp, Frame.adv] at hR hR' half hin
  simp only [rev_eq, Frame.opp, Frame.adv, Bool.not_not, end_eq] at hrL hrR hrR' hF
  cases c
  · -- the long triangle lies to the right of the direction `d`
    simp only [Bool.not_false, Bool.false_eq_true, ite_false] at *
    let x : T.Flags := Flags.mk _ _ ⟨L, hrL⟩
    let y : T.Flags := Flags.mk _ _ ⟨R', hR'⟩
    let z : T.Flags := Flags.mk _ _ ⟨R, hR⟩
    have hx : x.tile = L := tile_mk hrL
    have hy : y.tile = R' := tile_mk hR'
    have hz : z.tile = R := tile_mk hR
    have r₁ : T.r x = y := Subtype.ext (by
      rw [r_of_occ x hrR', rev_eq]
      simp only [x, y, Flags.mk, Frame.opp, e₃, Bool.not_true, Bool.not_false]
      congr 1
      rw [← end_eq, u_add_three]; module)
    have r₂ : T.r y = z := Subtype.ext (by
      rw [r_of_not y hin.1 hrR, rev_eq]
      simp only [y, z, Flags.mk, Flags.pt, Flags.dir, e₃, Bool.not_false]
      congr 1
      rw [u_add_three]; module)
    have r₃ : T.r z = x := Subtype.ext (by rw [r_of_occ z hL, rev_eq]; rfl)
    refine finish x y z r₁ r₂ r₃ ?_ ⟨_, hrR'⟩ ⟨_, hL⟩ ⟨_, by rw [hx]; exact half⟩ ?_ ?_ ?_ ?_
    · simp only [Flags.a, hx, hy, hz]
      simp only [x, y, z, Flags.mk, Flags.dir, hsign, ← sum]
      push_cast; ring
    · intro q h h' e
      have e' : x.pt + q • u x.dir = p + (T.side L - q) • u d := by
        change p + (T.side L : ℝ) • u d + q • u (d + 3) = _
        rw [u_add_three]; module
      rw [Flags.len, hx] at h'
      rw [e']
      intro ho
      rcases lt_trichotomy (T.side L - q) (T.side R) with h₁ | h₁ | h₁
      · exact absurd ho (empty₁ _ (by linarith) h₁ e)
      · rw [h₁]; rfl
      · exact absurd ho (empty₂ _ h₁ (by linarith) e)
    · intro q h h' e
      have e' : y.pt + q • u y.dir = p + (T.side R + q) • u d := by
        change p + (T.side R : ℝ) • u d + q • u d = _
        module
      rw [Flags.len, hy] at h'
      rw [e']
      exact empty₂ _ (by linarith) (by linarith) e
    · intro q h h' e
      rw [Flags.len, hz] at h'
      exact empty₁ q h h' e
    · rcases hF with ⟨-, h | h⟩ | ⟨-, h | h⟩ | ⟨-, h | h⟩
      · rw [h] at hc; simp at hc
      · exact .inl (Subtype.ext h)
      · exact .inr (.inr (Subtype.ext h))
      · rw [h] at hc; simp at hc
      · exact .inr (.inl (Subtype.ext h))
      · rw [h] at hc; simp at hc
  · -- the long triangle lies to the left
    simp only [Bool.not_true, ite_true] at *
    let x : T.Flags := Flags.mk _ _ ⟨L, hL⟩
    let y : T.Flags := Flags.mk _ _ ⟨R, hrR⟩
    let z : T.Flags := Flags.mk _ _ ⟨R', hrR'⟩
    have hx : x.tile = L := tile_mk hL
    have hy : y.tile = R := tile_mk hrR
    have hz : z.tile = R' := tile_mk hrR'
    have r₁ : T.r x = y := Subtype.ext (by rw [r_of_occ x hR, rev_eq]; rfl)
    have r₂ : T.r y = z := Subtype.ext (by
      have h : T.Flag R' ⟨y.pt, y.dir + 3, false⟩ := by
        simp only [y, Flags.mk, Flags.pt, Flags.dir, e₃]; exact hR'
      rw [r_of_not y hin.2 h, rev_eq]
      simp only [y, z, Flags.mk, Flags.pt, Flags.dir, e₃, Bool.not_false, end_eq])
    have r₃ : T.r z = x := Subtype.ext (by
      rw [r_of_occ z hrL, rev_eq]
      simp only [x, z, Flags.mk, Frame.opp, e₃, Bool.not_true, Bool.not_false]
      congr 1
      rw [u_add_three]; module)
    refine finish x y z r₁ r₂ r₃ ?_ ⟨_, hR⟩ ⟨_, hrL⟩ ⟨_, by rw [hx]; exact half⟩ ?_ ?_ ?_ ?_
    · simp only [Flags.a, hx, hy, hz]
      simp only [x, y, z, Flags.mk, Flags.dir, hsign, ← sum]
      push_cast; ring
    · intro q h h' e ho
      rw [Flags.len, hx] at h'
      rcases lt_trichotomy q (T.side R) with h₁ | h₁ | h₁
      · exact absurd ho (empty₁ q h h₁ e)
      · rw [h₁]; rfl
      · exact absurd ho (empty₂ q h₁ h' e)
    · intro q h h' e
      have e' : y.pt + q • u y.dir = p + (T.side R - q) • u d := by
        change p + (T.side R : ℝ) • u d + q • u (d + 3) = _
        rw [u_add_three]; module
      rw [Flags.len, hy] at h'
      rw [e']
      exact empty₁ _ (by linarith) (by linarith) e
    · intro q h h' e
      have e' : z.pt + q • u z.dir = p + (T.side L - q) • u d := by
        change p + (T.side L : ℝ) • u d + q • u (d + 3) = _
        rw [u_add_three]; module
      rw [Flags.len, hz] at h'
      rw [e']
      exact empty₂ _ (by linarith) (by linarith) e
    · rcases hF with ⟨-, h | h⟩ | ⟨-, h | h⟩ | ⟨-, h | h⟩
      · exact .inl (Subtype.ext h)
      · rw [h] at hc; simp at hc
      · rw [h] at hc; simp at hc
      · exact .inr (.inl (Subtype.ext h))
      · rw [h] at hc; simp at hc
      · exact .inr (.inr (Subtype.ext h))

/-- `t` has order three at a corner where not six triangles meet. -/
theorem t_three {F : T.Flags} (h : ¬T.Six F.pt) : T.t (T.t (T.t F)) = F := by
  refine ext' (by simp only [pt_t]) ?_
  obtain ⟨e, he⟩ := occ_iff_of_not_six h
  have key : ∀ G : T.Flags, G.pt = F.pt →
      (G.dir = e ∨ G.dir = e + 1 ∨ G.dir = e + 2) ∧
      ((T.t G).dir = G.dir - 1 ∨ (T.t G).dir = G.dir + 2) := fun G hG =>
    ⟨(he _).1 (hG ▸ ⟨_, G.flag⟩), dir_rotate G⟩
  have h₀ := key F rfl
  have h₁ := key (T.t F) (pt_t F)
  have h₂ := key (T.t (T.t F)) (by simp only [pt_t])
  have h₃ := key (T.t (T.t (T.t F))) (by simp only [pt_t])
  exact (by decide +kernel : ∀ e d₀ d₁ d₂ d₃ : ZMod 6, (d₀ = e ∨ d₀ = e + 1 ∨ d₀ = e + 2) →
    (d₁ = d₀ - 1 ∨ d₁ = d₀ + 2) → (d₁ = e ∨ d₁ = e + 1 ∨ d₁ = e + 2) →
    (d₂ = d₁ - 1 ∨ d₂ = d₁ + 2) → (d₂ = e ∨ d₂ = e + 1 ∨ d₂ = e + 2) →
    (d₃ = d₂ - 1 ∨ d₃ = d₂ + 2) → (d₃ = e ∨ d₃ = e + 1 ∨ d₃ = e + 2) → d₃ = d₀)
    e _ _ _ _ h₀.1 h₀.2 h₁.1 h₁.2 h₂.1 h₂.2 h₃.1

/-! ### Finitely many exceptions -/

/-- A flag of a regular segment that starts at a point where not six triangles meet. -/
def Good (F : T.Flags) : Prop := T.InRegular F.tile F.1 ∧ ¬T.Six F.pt

theorem finite_not_good (fin : {F | T.Final F}.Finite) : {F : T.Flags | ¬T.Good F}.Finite := by
  have inj : Function.Injective (Subtype.val : T.Flags → Frame) := Subtype.val_injective
  have f₁ : {F : T.Flags | ¬T.InRegular F.tile F.1}.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val)
      (((regular_segments fin).biUnion fun i _ => flags_finite (T.base i) (T.side i)).subset ?_)
      inj.injOn
    rintro _ ⟨F, hF, rfl⟩
    exact Set.mem_biUnion (x := F.tile) ⟨_, F.flag_tile, hF⟩ F.flag_tile
  have f₂ : {F : T.Flags | T.Six F.pt}.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val)
      (((finite_six fin).biUnion fun v _ => Set.finite_range fun d : ZMod 6 =>
        (⟨v, d, true⟩ : Frame)).subset ?_) inj.injOn
    rintro _ ⟨F, hF, rfl⟩
    exact Set.mem_biUnion (x := F.pt) hF ⟨F.dir, F.val_eq.symm⟩
  refine (f₁.union f₂).subset fun F hF => ?_
  by_contra h
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at h
  exact hF ⟨h.1, h.2⟩

/-! ### No finite part is closed under both permutations -/

/-- A set of flags that is closed under `s` and `t` is empty or infinite. -/
theorem not_finite_invariant {S : Set T.Flags} (hS : S.Nonempty) (hs : ∀ F ∈ S, T.s F ∈ S)
    (ht : ∀ F ∈ S, T.t F ∈ S) : ¬S.Finite := by
  intro fin
  -- a corner where the linear function `2 x + y` is largest
  obtain ⟨F, hF, hmax⟩ := fin.exists_maximalFor (fun F => 2 * F.pt.1 + F.pt.2) S hS
  have hmax : ∀ G ∈ S, 2 * G.pt.1 + G.pt.2 ≤ 2 * F.pt.1 + F.pt.2 := fun G hG =>
    (le_total _ _).elim (fun h => h) (hmax hG)
  -- both sides at this corner go down, which leaves two sectors
  have key : ∀ G ∈ S, G.pt = F.pt → G.dir = 2 ∨ G.dir = 3 := by
    intro G hG e
    have low : ∀ d, T.Flag G.tile ⟨G.pt, d, true⟩ → ∀ H ∈ S, H.pt = G.pt + G.len • u d →
        2 * ux d + uy d ≤ 0 := by
      intro d hd H hH e'
      have h := hmax H hH
      rw [e', ← e] at h
      simp only [u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
      have hn : 0 < G.len := by have := T.side_pos G.tile; unfold Flags.len; linarith
      have : (2 * ux d + uy d : ℝ) ≤ 0 := by
        by_contra! hlt
        nlinarith [mul_pos hn hlt]
      exact_mod_cast this
    have h₁ : 2 * ux G.dir + uy G.dir ≤ 0 := low _ G.flag _ (hs G hG) rfl
    have h₂ : 2 * ux (G.dir + 1) + uy (G.dir + 1) ≤ 0 := by
      have h := hmax _ (hs _ (hs G hG))
      have e₁ : (T.s (T.s G)).pt = G.pt + G.len • u (G.dir + 1) := by
        change (G.1.v + G.len • u G.1.d) + (T.s G).len • u (G.1.d + 2 * sg G.1.c) = _
        have : (T.s G).len = G.len := by unfold Flags.len; rw [tile_s]
        rw [this, u_two, G.2.2]
        simp only [sg, Flags.pt, Flags.dir, ite_true]
        module
      rw [e₁, ← e] at h
      simp only [u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
      have hn : 0 < G.len := by have := T.side_pos G.tile; unfold Flags.len; linarith
      have : (2 * ux (G.dir + 1) + uy (G.dir + 1) : ℝ) ≤ 0 := by
        by_contra! hlt
        nlinarith [mul_pos hn hlt]
      exact_mod_cast this
    exact (by decide +kernel : ∀ d, 2 * ux d + uy d ≤ 0 → 2 * ux (d + 1) + uy (d + 1) ≤ 0 →
      d = 2 ∨ d = 3) _ h₁ h₂
  have h₀ := key F hF rfl
  have h₁ := key _ (ht F hF) (pt_t F)
  have h₂ := key _ (ht _ (ht F hF)) (by simp only [pt_t])
  exact (by decide +kernel : ∀ d₀ d₁ d₂ : ZMod 6, (d₀ = 2 ∨ d₀ = 3) → (d₁ = 2 ∨ d₁ = 3) →
    (d₂ = 2 ∨ d₂ = 3) → (d₁ = d₀ - 1 ∨ d₁ = d₀ + 2) → (d₂ = d₁ - 1 ∨ d₂ = d₁ + 2) → False)
    _ _ _ h₀ h₁ h₂ (dir_rotate F) (dir_rotate _)

end Tiling
end Repeats
