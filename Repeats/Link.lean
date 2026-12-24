module

public import Repeats.Descent
public import Triangles.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Tilings of the complex plane

A family of triangles `Triangles.up` and `Triangles.down` in `ℂ` that covers the plane and has
disjoint interiors gives a `Tiling` in oblique coordinates. Two triangles with two common corners
give a final token, so finitely many such pairs give finitely many final tokens.
-/

@[expose] public section

namespace Repeats
open Triangles

/-- The corners of a triangle of side `n`: `p`, `p + n`, `p + n ω` if it points up and `p`, `p - n`,
`p - n ω` if it points down. -/
noncomputable def corners (b : Bool) (p : ℂ) (n : ℕ) : Set ℂ :=
  if b then {p, p + n, p + n * ω} else {p, p - n, p - n * ω}

/-- The closed triangle with these corners. -/
noncomputable def tri (b : Bool) (p : ℂ) (n : ℕ) : Set ℂ := convexHull ℝ (corners b p n)

theorem corners_true (p : ℂ) (n : ℕ) : corners true p n = {p, p + n, p + n * ω} := rfl

theorem corners_false (p : ℂ) (n : ℕ) : corners false p n = {p, p - n, p - n * ω} := rfl

theorem tri_true (p : ℂ) (n : ℕ) : tri true p n = up p n := rfl

theorem tri_false (p : ℂ) (n : ℕ) : tri false p n = down p n := rfl

/-- The point with the oblique coordinates `x`. -/
noncomputable def emb (x : ℝ × ℝ) : ℂ := pt x.1 x.2

/-- The oblique coordinates of a point. -/
noncomputable def coord (z : ℂ) : ℝ × ℝ := (cu z, cv z)

theorem emb_coord (z : ℂ) : emb (coord z) = z := pt_coord z

theorem coord_emb (x : ℝ × ℝ) : coord (emb x) = x := Prod.ext (cu_pt _ _) (cv_pt _ _)

theorem emb_injective : Function.Injective emb := fun x y h => by
  rw [← coord_emb x, h, coord_emb]

theorem emb_mk (a b : ℝ) : emb (a, b) = a + b * ω := rfl

theorem emb_add_smul (x y : ℝ × ℝ) (t : ℝ) : emb (x + t • y) = emb x + t * emb y := by
  simp only [emb, pt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

/-- The directions of the two frames that we use, and of their second and third sides. -/
theorem u_values : u 0 = (1, 0) ∧ u (0 + sg true) = (0, 1) ∧ u (0 + 2 * sg true) = (-1, 1) ∧
    u 3 = (-1, 0) ∧ u (3 + sg true) = (0, -1) ∧ u (3 + 2 * sg true) = (1, -1) := by
  have h₁ : ux 0 = 1 ∧ ux (0 + sg true) = 0 ∧ ux (0 + 2 * sg true) = -1 ∧ ux 3 = -1 ∧
      ux (3 + sg true) = 0 ∧ ux (3 + 2 * sg true) = 1 := by decide +kernel
  have h₂ : uy 0 = 0 ∧ uy (0 + sg true) = 1 ∧ uy (0 + 2 * sg true) = 1 ∧ uy 3 = 0 ∧
      uy (3 + sg true) = -1 ∧ uy (3 + 2 * sg true) = -1 := by decide +kernel
  simp only [u, h₁, h₂]
  norm_num

/-- The frame of a triangle at its first corner. -/
noncomputable def frame (b : Bool) (p : ℂ) : Frame := ⟨coord p, if b then 0 else 3, true⟩

theorem frame_true (p : ℂ) : frame true p = ⟨(cu p, cv p), 0, true⟩ := rfl

theorem frame_false (p : ℂ) : frame false p = ⟨(cu p, cv p), 3, true⟩ := rfl

theorem bary_up {X Y n a b c : ℝ} {x : ℝ × ℝ} :
    Bary ⟨(X, Y), 0, true⟩ n x a b c ↔ a + b + c = n ∧ x.1 = X + a ∧ x.2 = Y + b := by
  obtain ⟨h₁, h₂, -⟩ := u_values
  simp only [Bary, h₁, h₂]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring,
      by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring⟩
  · rintro ⟨e, e₁, e₂⟩
    exact ⟨e, Prod.ext (by rw [e₁]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
      (by rw [e₂]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)⟩

theorem bary_down {X Y n a b c : ℝ} {x : ℝ × ℝ} :
    Bary ⟨(X, Y), 3, true⟩ n x a b c ↔ a + b + c = n ∧ x.1 = X - a ∧ x.2 = Y - b := by
  obtain ⟨-, -, -, h₁, h₂, -⟩ := u_values
  simp only [Bary, h₁, h₂]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring,
      by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring⟩
  · rintro ⟨e, e₁, e₂⟩
    exact ⟨e, Prod.ext (by rw [e₁]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
      (by rw [e₂]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)⟩

variable {b : Bool} {p z : ℂ} {n : ℕ} {x : ℝ × ℝ}

theorem mem_up' (hn : 0 < n) :
    z ∈ up p n ↔ cu p ≤ cu z ∧ cv p ≤ cv z ∧ cu z + cv z ≤ cu p + cv p + n := by
  have := mem_up (x := cu p) (y := cv p) (z := z) hn
  rwa [pt_coord] at this

theorem mem_down' (hn : 0 < n) :
    z ∈ down p n ↔ cu z ≤ cu p ∧ cv z ≤ cv p ∧ cu p + cv p - n ≤ cu z + cv z := by
  have := mem_down (x := cu p - n) (y := cv p - n) (z := z) hn
  rw [sub_add_cancel, sub_add_cancel, pt_coord] at this
  rw [this]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, h₂, by linarith⟩

theorem covers_iff (hn : 0 < n) : Covers (frame b p) n x ↔ emb x ∈ tri b p n := by
  cases b
  · rw [tri_false, mem_down' hn, emb, cu_pt, cv_pt]
    simp only [Covers, frame_false, bary_down]
    constructor
    · rintro ⟨a, b, c, ha, hb, hc, e, e₁, e₂⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨cu p - x.1, cv p - x.2, n - (cu p - x.1) - (cv p - x.2), by linarith, by linarith,
        by linarith, by ring, by ring, by ring⟩
  · rw [tri_true, mem_up' hn, emb, cu_pt, cv_pt]
    simp only [Covers, frame_true, bary_up]
    constructor
    · rintro ⟨a, b, c, ha, hb, hc, e, e₁, e₂⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨x.1 - cu p, x.2 - cv p, n - (x.1 - cu p) - (x.2 - cv p), by linarith, by linarith,
        by linarith, by ring, by ring, by ring⟩

theorem continuous_cv : Continuous cv := Complex.continuous_im.mul continuous_const

theorem continuous_cu : Continuous cu := Complex.continuous_re.sub (continuous_cv.div_const 2)

theorem inner_interior (hn : 0 < n) (h : Inner (frame b p) n x) : emb x ∈ interior (tri b p n) := by
  have sum := continuous_cu.add continuous_cv
  cases b
  · simp only [Inner, frame_false, bary_down] at h
    obtain ⟨a, b, c, ha, hb, hc, e, e₁, e₂⟩ := h
    refine interior_maximal (t := {z | cu z < cu p} ∩ {z | cv z < cv p} ∩
      {z | cu p + cv p - n < cu z + cv z}) (fun z hz => ?_)
      (((isOpen_lt continuous_cu continuous_const).inter
        (isOpen_lt continuous_cv continuous_const)).inter (isOpen_lt continuous_const sum))
      ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hz
      rw [tri_false, mem_down' hn]
      exact ⟨le_of_lt h₁, le_of_lt h₂, le_of_lt h₃⟩
    · simp only [Set.mem_ofPred_eq, emb, cu_pt]; linarith
    · simp only [Set.mem_ofPred_eq, emb, cv_pt]; linarith
    · simp only [Set.mem_ofPred_eq, emb, cu_pt, cv_pt]; linarith
  · simp only [Inner, frame_true, bary_up] at h
    obtain ⟨a, b, c, ha, hb, hc, e, e₁, e₂⟩ := h
    refine interior_maximal (t := {z | cu p < cu z} ∩ {z | cv p < cv z} ∩
      {z | cu z + cv z < cu p + cv p + n}) (fun z hz => ?_)
      (((isOpen_lt continuous_const continuous_cu).inter
        (isOpen_lt continuous_const continuous_cv)).inter (isOpen_lt sum continuous_const))
      ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hz
      rw [tri_true, mem_up' hn]
      exact ⟨le_of_lt h₁, le_of_lt h₂, le_of_lt h₃⟩
    · simp only [Set.mem_ofPred_eq, emb, cu_pt]; linarith
    · simp only [Set.mem_ofPred_eq, emb, cv_pt]; linarith
    · simp only [Set.mem_ofPred_eq, emb, cu_pt, cv_pt]; linarith

/-- The corners of the frames of a triangle. -/
theorem v_of_mem_flags {F G : Frame} {r : ℝ} (h : G ∈ flags F r) :
    G.v = F.v ∨ G.v = F.v + r • u F.d ∨ G.v = F.v + r • u F.d + r • u (F.d + 2 * sg F.c) := by
  simp only [flags, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem emb_mem_corners {G : Frame} (h : G ∈ flags (frame b p) n) : emb G.v ∈ corners b p n := by
  obtain ⟨h₁, -, h₂, h₃, -, h₄⟩ := u_values
  have e₁ : emb (1, 0) = 1 := by
    rw [emb_mk, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero]
  have e₂ : emb (-1, 1) = ω - 1 := by
    rw [emb_mk, Complex.ofReal_neg, Complex.ofReal_one]; ring
  have e₃ : emb (-1, 0) = -1 := by
    rw [emb_mk, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero]
  have e₄ : emb (1, -1) = 1 - ω := by
    rw [emb_mk, Complex.ofReal_neg, Complex.ofReal_one]; ring
  have ep : emb (cu p, cv p) = p := emb_coord p
  have key := v_of_mem_flags h
  cases b
  · simp only [frame_false, h₃, h₄] at key
    simp only [corners_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases key with e | e | e
    · exact .inl (by rw [e, ep])
    · exact .inr (.inl (by rw [e, emb_add_smul, e₃, ep, Complex.ofReal_natCast]; ring))
    · exact .inr (.inr (by
        rw [e, emb_add_smul, emb_add_smul, e₃, e₄, ep, Complex.ofReal_natCast]; ring))
  · simp only [frame_true, h₁, h₂] at key
    simp only [corners_true, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases key with e | e | e
    · exact .inl (by rw [e, ep])
    · exact .inr (.inl (by rw [e, emb_add_smul, e₁, ep, Complex.ofReal_natCast]; ring))
    · exact .inr (.inr (by
        rw [e, emb_add_smul, emb_add_smul, e₁, e₂, ep, Complex.ofReal_natCast]; ring))

/-! ### From a family of triangles to a tiling -/

variable {ι : Type*} {isUp : ι → Bool} {pos : ι → ℂ} {side : ι → ℕ}

/-- The triangles cover the plane and have disjoint interiors. -/
structure IsTiling (isUp : ι → Bool) (pos : ι → ℂ) (side : ι → ℕ) : Prop where
  one_le : ∀ i, 1 ≤ side i
  cover : ∀ z, ∃ i, z ∈ tri (isUp i) (pos i) (side i)
  disj : ∀ i j, i ≠ j → Disjoint (interior (tri (isUp i) (pos i) (side i)))
    (interior (tri (isUp j) (pos j) (side j)))

/-- The triangles `i` and `j` have two corners in common, that is, they share a side. -/
def Shares (isUp : ι → Bool) (pos : ι → ℂ) (side : ι → ℕ) (i j : ι) : Prop :=
  i ≠ j ∧ ∃ z w, z ≠ w ∧ z ∈ corners (isUp i) (pos i) (side i) ∧
    w ∈ corners (isUp i) (pos i) (side i) ∧ z ∈ corners (isUp j) (pos j) (side j) ∧
    w ∈ corners (isUp j) (pos j) (side j)

/-- The tiling in oblique coordinates. -/
noncomputable def IsTiling.tiling (h : IsTiling isUp pos side) : Tiling ι where
  base i := frame (isUp i) (pos i)
  side := side
  one_le := h.one_le
  cover x := (h.cover (emb x)).imp fun i hi => (covers_iff (h.one_le i)).2 hi
  disj i j x hi hj := by
    by_contra hij
    exact Set.disjoint_left.1 (h.disj i j hij) (inner_interior (h.one_le i) hi)
      (inner_interior (h.one_le j) hj)

theorem u_opp (d : ZMod 6) (c : Bool) : u (d + sg !c) = u d - u (d + sg c) := by
  have h₁ : ∀ d c, ux (d + sg !c) = ux d - ux (d + sg c) := by decide +kernel
  have h₂ : ∀ d c, uy (d + sg !c) = uy d - uy (d + sg c) := by decide +kernel
  ext <;> simp [u, h₁, h₂]

/-- A triangle does not lie on both sides of a line. -/
theorem Tiling.Flag.ne_opp {T : Tiling ι} {i j : ι} {F : Frame} (h : T.Flag i F)
    (h' : T.Flag j F.opp) : i ≠ j := by
  rintro rfl
  have hn := T.side_pos i
  set r : ℝ := ((T.side i : ℕ) : ℝ)
  have hx : Inner F r (F.v + (r / 3) • u F.d + (r / 3) • u (F.d + sg F.c)) :=
    ⟨r / 3, r / 3, r / 3, by linarith, by linarith, by linarith, by ring, rfl⟩
  obtain ⟨a, b, c, ha, hb, hc, -, e⟩ := h'.inner.1 (h.inner.2 hx)
  simp only [Frame.opp, u_opp] at e
  have e' : F.v + ((r / 3) • u F.d + (r / 3) • u (F.d + sg F.c)) =
      F.v + ((a + b) • u F.d + (-b) • u (F.d + sg F.c)) :=
    (add_assoc _ _ _).symm.trans (e.trans (by module))
  have := (coord_unique (add_left_cancel e')).2
  linarith

/-- A final token belongs to two triangles with two common corners. -/
theorem IsTiling.shares_of_final (h : IsTiling isUp pos side) {F : Frame} (hF : h.tiling.Final F) :
    ∃ i j, Shares isUp pos side i j ∧ F ∈ flags (frame (isUp i) (pos i)) (side i) := by
  obtain ⟨i, j, hi, hj, e⟩ := hF
  have e' : (side i : ℝ) = side j := congrArg (Nat.cast : ℕ → ℝ) e
  have hw : emb (F.v + (side i : ℝ) • u F.d) ∈ corners (isUp j) (pos j) (side j) := by
    rw [e']
    exact emb_mem_corners (G := F.opp.rev (side j)) hj.rev
  refine ⟨i, j, ⟨hi.ne_opp hj, emb F.v, emb (F.v + (side i : ℝ) • u F.d), fun eq => ?_,
    emb_mem_corners (G := F) hi, emb_mem_corners (G := F.rev (side i)) hi.rev,
    emb_mem_corners (G := F.opp) hj, hw⟩, hi⟩
  rcases smul_eq_zero.1 (add_eq_left.1 (emb_injective eq).symm) with h0 | h0
  · have := h.one_le i
    rw [Nat.cast_eq_zero] at h0
    omega
  · exact Tiling.u_ne_zero _ h0

/-- Finitely many pairs of triangles that share a side give finitely many final tokens. -/
theorem IsTiling.finite_final (h : IsTiling isUp pos side)
    (fin : {q : ι × ι | Shares isUp pos side q.1 q.2}.Finite) : {F | h.tiling.Final F}.Finite := by
  refine (fin.biUnion fun q _ => flags_finite (frame (isUp q.1) (pos q.1)) (side q.1)).subset ?_
  intro F hF
  obtain ⟨i, j, hs, hf⟩ := h.shares_of_final hF
  exact Set.mem_biUnion (x := (i, j)) hs hf

end Repeats
