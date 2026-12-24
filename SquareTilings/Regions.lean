module

public import SquareTilings.Quarter
import Mathlib.Tactic

/-!
# The half-plane and the plane with one extra square

The four quarter-planes are placed like a pinwheel around `[0, s) x [0, s)`.
`put_iff` treats one coordinate, and `quad_cases` says that the four regions and
the central square partition the plane.
-/

@[expose] public section

namespace SquareTilings
open Finset

/-- One square of each side `1, 2, 3, …` tiles the half-plane `v ≥ 0`. -/
theorem half_plane : ∃ (x : ℕ → ℤ) (y : ℕ → ℕ), ∀ (u : ℤ) (v : ℕ),
    ∃! n : ℕ, 1 ≤ n ∧ (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n) := by
  obtain ⟨k, x, y, h, -⟩ := quarter_planes 2 (by norm_num)
  refine ⟨fun n => if k n = 0 then (x n : ℤ) else -(x n : ℤ) - n, y, ?_⟩
  intro u v
  have key (n : ℕ) : ((if k n = 0 then (x n : ℤ) else -(x n : ℤ) - n) ≤ u ∧
      u < (if k n = 0 then (x n : ℤ) else -(x n : ℤ) - n) + n) ∧ (y n ≤ v ∧ v < y n + n) ↔
      k n = (if 0 ≤ u then 0 else 1) ∧
        Covers (x n) (y n) n (if 0 ≤ u then u.toNat else (-u - 1).toNat) v := by
    unfold Covers
    have hk : k n = 0 ∨ k n = 1 := by
      have := (k n).isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | h
      · exact Or.inl (Fin.ext (by simp; omega))
      · exact Or.inr (Fin.ext (by simpa using h))
    rcases hk with hk | hk <;> by_cases hu : 0 ≤ u <;> simp [hk, hu] <;> omega
  simp only [key]
  exact h _ _ v

/-- Coordinate of a square of side `n` at distance `x` from the line `a`, on the
right for `σ = true` and on the left for `σ = false`. -/
noncomputable def put (σ : Bool) (a : ℝ) (x n : ℕ) : ℝ := if σ then a + x else a - x - n

/-- The side of the line `a` on which such squares lie. -/
def Side (σ : Bool) (a u : ℝ) : Prop := if σ then a ≤ u else u < a

/-- The unit cell of the quarter-plane that contains the point with coordinate `u`. -/
noncomputable def cell (σ : Bool) (a u : ℝ) : ℕ := if σ then ⌊u - a⌋₊ else ⌈a - u⌉₊ - 1

/-- A point lies in a square iff its cell does. -/
theorem put_iff (σ : Bool) (a u : ℝ) (x n : ℕ) :
    (put σ a x n ≤ u ∧ u < put σ a x n + n) ↔
      Side σ a u ∧ x ≤ cell σ a u ∧ cell σ a u < x + n := by
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  cases σ
  · simp only [put, Side, cell, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : x < ⌈a - u⌉₊ := Nat.lt_ceil.mpr (by linarith)
      have h4 : ⌈a - u⌉₊ ≤ x + n := Nat.ceil_le.mpr (by push_cast; linarith)
      exact ⟨by linarith, by omega, by omega⟩
    · rintro ⟨h0, h1, h2⟩
      have h3 : 0 < ⌈a - u⌉₊ := Nat.ceil_pos.mpr (by linarith)
      have h4 : (x : ℝ) < a - u := Nat.lt_ceil.mp (by omega)
      have h5 : a - u ≤ ((x + n : ℕ) : ℝ) := Nat.ceil_le.mp (by omega)
      push_cast at h5
      constructor <;> linarith
  · simp only [put, Side, cell, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ u - a := by linarith
      exact ⟨by linarith, (Nat.le_floor_iff h0).mpr (by linarith),
        (Nat.floor_lt h0).mpr (by push_cast; linarith)⟩
    · rintro ⟨h0, h1, h2⟩
      have h0' : 0 ≤ u - a := by linarith
      have h3 := (Nat.le_floor_iff h0').mp h1
      have h4 := (Nat.floor_lt h0').mp h2
      push_cast at h4
      constructor <;> linarith

/-- Orientations `sx b`, `sy b` and corners `(ax s b, ay s b)` of the four quarter-planes. -/
def sx : Fin 4 → Bool := ![true, false, false, true]
@[inherit_doc sx] def sy : Fin 4 → Bool := ![true, true, false, false]
@[inherit_doc sx] noncomputable def ax (s : ℝ) : Fin 4 → ℝ := ![s, s, 0, 0]
@[inherit_doc sx] noncomputable def ay (s : ℝ) : Fin 4 → ℝ := ![0, s, s, 0]

/-- The point `(u, v)` lies in the quarter-plane number `b`. -/
def Quad (s : ℝ) (b : Fin 4) (u v : ℝ) : Prop := Side (sx b) (ax s b) u ∧ Side (sy b) (ay s b) v

/-- Each point is in the central square or in exactly one quarter-plane. -/
theorem quad_cases {s : ℝ} (hs : 0 ≤ s) (u v : ℝ) :
    (((0 ≤ u ∧ u < s) ∧ (0 ≤ v ∧ v < s)) ∧ ∀ b, ¬ Quad s b u v) ∨
    (¬ ((0 ≤ u ∧ u < s) ∧ (0 ≤ v ∧ v < s)) ∧ ∃! b, Quad s b u v) := by
  have q0 : Quad s 0 u v ↔ s ≤ u ∧ 0 ≤ v := by simp [Quad, Side, sx, sy, ax, ay]
  have q1 : Quad s 1 u v ↔ u < s ∧ s ≤ v := by simp [Quad, Side, sx, sy, ax, ay]
  have q2 : Quad s 2 u v ↔ u < 0 ∧ v < s := by simp [Quad, Side, sx, sy, ax, ay]
  have q3 : Quad s 3 u v ↔ 0 ≤ u ∧ v < 0 := by simp [Quad, Side, sx, sy, ax, ay]
  have uniq (b : Fin 4) (hb : Quad s b u v) (h : ∀ c, c ≠ b → ¬ Quad s c u v) :
      ∃! b, Quad s b u v := ⟨b, hb, fun c hc => by_contra fun hne => h c hne hc⟩
  rcases lt_or_ge u 0 with u0 | u0 <;> rcases lt_or_ge u s with us | us <;>
    rcases lt_or_ge v 0 with v0 | v0 <;> rcases lt_or_ge v s with vs | vs
  all_goals first
    | (exfalso; linarith)
    | (left
       refine ⟨⟨⟨u0, us⟩, ⟨v0, vs⟩⟩, fun b => ?_⟩
       fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, q0, q1, q2, q3] <;>
         rintro ⟨h1, h2⟩ <;> linarith)
    | (right
       refine ⟨by rintro ⟨⟨h1, h2⟩, h3, h4⟩; linarith, ?_⟩
       first
        | (refine uniq 0 (q0.2 ⟨by linarith, by linarith⟩) fun c hc => ?_
           fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, q1, q2, q3] <;>
             first | exact absurd rfl hc | (rintro ⟨h1, h2⟩; linarith))
        | (refine uniq 1 (q1.2 ⟨by linarith, by linarith⟩) fun c hc => ?_
           fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, q0, q2, q3] <;>
             first | exact absurd rfl hc | (rintro ⟨h1, h2⟩; linarith))
        | (refine uniq 2 (q2.2 ⟨by linarith, by linarith⟩) fun c hc => ?_
           fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, q0, q1, q3] <;>
             first | exact absurd rfl hc | (rintro ⟨h1, h2⟩; linarith))
        | (refine uniq 3 (q3.2 ⟨by linarith, by linarith⟩) fun c hc => ?_
           fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, q0, q1, q2] <;>
             first | exact absurd rfl hc | (rintro ⟨h1, h2⟩; linarith)))

/-- Side number `0` is the extra square; side number `n ≥ 1` is `n`. -/
def sideOf (s : ℝ) (n : ℕ) : ℝ := if n = 0 then s else n

/-- Position in the plane of the square of side `n`. -/
noncomputable def planeX (s : ℝ) (k : ℕ → Fin 4) (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else put (sx (k n)) (ax s (k n)) (x n) n

@[inherit_doc planeX]
noncomputable def planeY (s : ℝ) (k : ℕ → Fin 4) (y : ℕ → ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else put (sy (k n)) (ay s (k n)) (y n) n

/-- Four tiled quarter-planes around a square of side `s` tile the plane. -/
theorem pinwheel_plane {s : ℝ} (hs : 0 ≤ s) {k : ℕ → Fin 4} {x y : ℕ → ℕ}
    (h : ∀ c u v, ∃! n, 1 ≤ n ∧ k n = c ∧ Covers (x n) (y n) n u v) (u v : ℝ) :
    ∃! n : ℕ, (planeX s k x n ≤ u ∧ u < planeX s k x n + sideOf s n) ∧
      (planeY s k y n ≤ v ∧ v < planeY s k y n + sideOf s n) := by
  have zero : ((planeX s k x 0 ≤ u ∧ u < planeX s k x 0 + sideOf s 0) ∧
      (planeY s k y 0 ≤ v ∧ v < planeY s k y 0 + sideOf s 0)) ↔
      ((0 ≤ u ∧ u < s) ∧ (0 ≤ v ∧ v < s)) := by simp [planeX, planeY, sideOf]
  have pos (n : ℕ) (hn : 1 ≤ n) : ((planeX s k x n ≤ u ∧ u < planeX s k x n + sideOf s n) ∧
      (planeY s k y n ≤ v ∧ v < planeY s k y n + sideOf s n)) ↔
      Quad s (k n) u v ∧ Covers (x n) (y n) n
        (cell (sx (k n)) (ax s (k n)) u) (cell (sy (k n)) (ay s (k n)) v) := by
    have h0 : n ≠ 0 := by omega
    simp only [planeX, planeY, sideOf, h0, ite_false]
    rw [put_iff, put_iff]
    unfold Quad Covers
    tauto
  rcases quad_cases hs u v with ⟨hc, hno⟩ | ⟨hc, b, hb, hbu⟩
  · refine ⟨0, zero.2 hc, fun n hn => ?_⟩
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact h0
    · exact absurd ((pos n h0).1 hn).1 (hno _)
  · obtain ⟨n, ⟨hn, hk, hcov⟩, hu⟩ := h b (cell (sx b) (ax s b) u) (cell (sy b) (ay s b) v)
    refine ⟨n, (pos n hn).2 (by rw [hk]; exact ⟨hb, hcov⟩), fun m hm => ?_⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exact absurd (zero.1 hm) hc
    · obtain ⟨h1, h2⟩ := (pos m h0).1 hm
      have h3 : k m = b := hbu _ h1
      rw [h3] at h2
      exact hu m ⟨h0, h3, h2⟩

/-- One square of each side `1, 2, 3, …` and one extra square of any real side
`s` tile the plane. -/
theorem plane_with_guest (s : ℝ) (hs : 0 ≤ s) : ∃ x y : ℕ → ℝ, ∀ u v : ℝ,
    ∃! n : ℕ, (x n ≤ u ∧ u < x n + sideOf s n) ∧ (y n ≤ v ∧ v < y n + sideOf s n) := by
  obtain ⟨k, x, y, h, -⟩ := quarter_planes 4 (by norm_num)
  exact ⟨planeX s k x, planeY s k y, pinwheel_plane hs h⟩

end SquareTilings
