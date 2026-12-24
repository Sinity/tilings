module

public import Repeats.Frame
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The corners of a tiling

A point that is a corner of some triangle is a corner of exactly six triangles, or it lies inside a
side of one triangle and is a corner of three others (`Tiling.vertex`).
-/

@[expose] public section

namespace Repeats
open Filter Topology

/-- A tiling of the plane by triangles of the triangular directions, whose sides are positive
integers. The corners can be any points. -/
structure Tiling (ι : Type*) where
  /-- one of the six frames of each triangle -/
  base : ι → Frame
  side : ι → ℕ
  one_le : ∀ i, 1 ≤ side i
  cover : ∀ x, ∃ i, Covers (base i) (side i) x
  disj : ∀ i j x, Inner (base i) (side i) x → Inner (base j) (side j) x → i = j

namespace Tiling
variable {ι : Type*} (T : Tiling ι)

/-- `F` is one of the six frames of the triangle `i`. -/
def Flag (i : ι) (F : Frame) : Prop := F ∈ flags (T.base i) (T.side i)

/-- Some triangle has a corner in the position `F`. -/
def Occ (F : Frame) : Prop := ∃ i, T.Flag i F

/-- The point `v` lies inside a side of the triangle `j`. This side has direction `d`, and `j` lies
to its left. -/
def Half (v : ℝ × ℝ) (d : ZMod 6) (j : ι) : Prop :=
  ∃ p a c, 0 < a ∧ 0 < c ∧ T.Flag j ⟨p, d, true⟩ ∧ Bary ⟨p, d, true⟩ (T.side j) v a 0 c

variable {T} {i j : ι} {F G : Frame} {v x : ℝ × ℝ} {d e s : ZMod 6}

theorem Flag.flip (h : T.Flag i F) : T.Flag i F.flip := flip_mem_flags h
theorem Flag.turn (h : T.Flag i F) : T.Flag i (F.turn (T.side i)) := turn_mem_flags h
theorem Flag.rev (h : T.Flag i F) : T.Flag i (F.rev (T.side i)) := h.turn.flip

theorem side_pos (T : Tiling ι) (i : ι) : (1 : ℝ) ≤ T.side i := by exact_mod_cast T.one_le i

theorem Flag.covers (h : T.Flag i F) :
    Covers (T.base i) (T.side i) x ↔ Covers F (T.side i) x :=
  ⟨(same_triangle h x).1, (same_triangle (mem_flags_symm h) x).1⟩

theorem Flag.inner (h : T.Flag i F) :
    Inner (T.base i) (T.side i) x ↔ Inner F (T.side i) x :=
  ⟨(same_triangle h x).2, (same_triangle (mem_flags_symm h) x).2⟩

/-- Every triangle has a frame in direction `s` or in the opposite direction. -/
theorem exists_flag (T : Tiling ι) (i : ι) (s : ZMod 6) :
    ∃ p, T.Flag i ⟨p, s, true⟩ ∨ T.Flag i ⟨p, s + 3, true⟩ := by
  obtain ⟨p, d, h⟩ : ∃ p d, T.Flag i ⟨p, d, true⟩ := by
    have h : T.Flag i (T.base i) := self_mem_flags _ _
    rcases hc : (T.base i).c with _ | _
    · exact ⟨_, _, by simpa [Frame.flip, hc] using h.flip⟩
    · exact ⟨(T.base i).v, (T.base i).d, by rw [← hc]; exact h⟩
  have key : ∀ d s : ZMod 6, d = s ∨ d + 2 * sg true = s ∨ d + 2 * sg true + 2 * sg true = s ∨
      d = s + 3 ∨ d + 2 * sg true = s + 3 ∨ d + 2 * sg true + 2 * sg true = s + 3 := by
    decide +kernel
  rcases key d s with e | e | e | e | e | e
  · exact ⟨_, .inl (e ▸ h)⟩
  · exact ⟨_, .inl (by rw [← e]; exact h.turn)⟩
  · exact ⟨_, .inl (by rw [← e]; exact h.turn.turn)⟩
  · exact ⟨_, .inr (e ▸ h)⟩
  · exact ⟨_, .inr (by rw [← e]; exact h.turn)⟩
  · exact ⟨_, .inr (by rw [← e]; exact h.turn.turn)⟩

/-! ### Local finiteness -/

/-- Near a point of a triangle there is a square of fixed size inside the triangle. -/
theorem exists_square (h : Covers (T.base i) (T.side i) x) :
    ∃ z : ℝ × ℝ, |z.1 - x.1| ≤ 1 ∧ |z.2 - x.2| ≤ 1 ∧ ∀ y : ℝ × ℝ,
      |y.1 - z.1| < 1 / 6 → |y.2 - z.2| < 1 / 6 → Inner (T.base i) (T.side i) y := by
  have hn := T.side_pos i
  set n : ℝ := (T.side i : ℝ)
  -- in coordinates, the square around `(a - a / n + 1 / 3, b - b / n + 1 / 3)`
  have est : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = n →
      0 ≤ a / n ∧ 0 ≤ b / n ∧ a / n + b / n ≤ 1 ∧ 0 ≤ a - a / n ∧ 0 ≤ b - b / n ∧
      a - a / n + (b - b / n) ≤ n - 1 := by
    intro a b c ha hb hc e
    have h₁ : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - t / n := fun t ht => by
      have := div_le_self ht hn
      linarith
    have h₂ := h₁ c hc
    have h₃ : a / n + b / n + c / n = 1 := by
      rw [← add_div, ← add_div, e, div_self (by linarith)]
    have h₄ : 0 ≤ c / n := by positivity
    exact ⟨by positivity, by positivity, by linarith, h₁ a ha, h₁ b hb, by linarith⟩
  have dir : u 0 = (1, 0) ∧ u (0 + sg true) = (0, 1) ∧ u (0 + 3) = (-1, 0) ∧
      u (0 + 3 + sg true) = (0, -1) := by
    have h₁ : ux 0 = 1 ∧ ux (0 + sg true) = 0 ∧ ux (0 + 3) = -1 ∧ ux (0 + 3 + sg true) = 0 := by
      decide +kernel
    have h₂ : uy 0 = 0 ∧ uy (0 + sg true) = 1 ∧ uy (0 + 3) = 0 ∧ uy (0 + 3 + sg true) = -1 := by
      decide +kernel
    simp only [u, h₁, h₂]
    norm_num
  obtain ⟨p, hp | hp⟩ := T.exists_flag i 0
  · obtain ⟨a, b, c, ha, hb, hc, e, rfl⟩ := hp.covers.1 h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := est a b c ha hb hc e
    simp only [dir]
    refine ⟨p + (a - a / n + 1 / 3, b - b / n + 1 / 3), ?_, ?_, fun y hy₁ hy₂ => hp.inner.2 ?_⟩
    · rw [abs_le]; constructor <;> simp <;> linarith
    · rw [abs_le]; constructor <;> simp <;> linarith
    · rw [abs_lt] at hy₁ hy₂
      simp only [Prod.fst_add, Prod.snd_add] at hy₁ hy₂
      refine ⟨y.1 - p.1, y.2 - p.2, n - (y.1 - p.1) - (y.2 - p.2), by linarith, by linarith,
        by linarith, by ring, ?_⟩
      ext <;> simp only [dir] <;> simp
  · obtain ⟨a, b, c, ha, hb, hc, e, rfl⟩ := hp.covers.1 h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := est a b c ha hb hc e
    simp only [dir]
    refine ⟨p - (a - a / n + 1 / 3, b - b / n + 1 / 3), ?_, ?_, fun y hy₁ hy₂ => hp.inner.2 ?_⟩
    · rw [abs_le]; constructor <;> simp <;> linarith
    · rw [abs_le]; constructor <;> simp <;> linarith
    · rw [abs_lt] at hy₁ hy₂
      simp only [Prod.fst_sub, Prod.snd_sub] at hy₁ hy₂
      refine ⟨p.1 - y.1, p.2 - y.2, n - (p.1 - y.1) - (p.2 - y.2), by linarith, by linarith,
        by linarith, by ring, ?_⟩
      ext <;> simp only [dir] <;> simp

/-- Only finitely many triangles meet a bounded region. -/
theorem finite_near (T : Tiling ι) (v : ℝ × ℝ) (r : ℝ) :
    {i | ∃ x : ℝ × ℝ, |x.1 - v.1| ≤ r ∧ |x.2 - v.2| ≤ r ∧
      Covers (T.base i) (T.side i) x}.Finite := by
  classical
  set S := {i | ∃ x : ℝ × ℝ, |x.1 - v.1| ≤ r ∧ |x.2 - v.2| ≤ r ∧ Covers (T.base i) (T.side i) x}
  have H : ∀ i ∈ S, ∃ z : ℝ × ℝ, |z.1 - v.1| ≤ r + 1 ∧ |z.2 - v.2| ≤ r + 1 ∧ ∀ y : ℝ × ℝ,
      |y.1 - z.1| < 1 / 6 → |y.2 - z.2| < 1 / 6 → Inner (T.base i) (T.side i) y := by
    rintro i ⟨x, h₁, h₂, h⟩
    obtain ⟨z, h₃, h₄, h₅⟩ := exists_square h
    rw [abs_le] at h₁ h₂ h₃ h₄
    exact ⟨z, by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith,
      h₅⟩
  choose! z hz₁ hz₂ hz using H
  refine Set.Finite.of_injOn (f := fun i => (⌊7 * (z i).1⌋, ⌊7 * (z i).2⌋))
    (t := Set.Icc (⌊7 * (v.1 - r - 1)⌋) ⌊7 * (v.1 + r + 1)⌋ ×ˢ
      Set.Icc (⌊7 * (v.2 - r - 1)⌋) ⌊7 * (v.2 + r + 1)⌋) ?_ ?_
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))
  · intro i hi
    have h₁ := abs_le.1 (hz₁ i hi)
    have h₂ := abs_le.1 (hz₂ i hi)
    exact ⟨⟨Int.floor_le_floor (by linarith), Int.floor_le_floor (by linarith)⟩,
      ⟨Int.floor_le_floor (by linarith), Int.floor_le_floor (by linarith)⟩⟩
  · intro i hi j hj e
    simp only [Prod.mk.injEq] at e
    have h₁ := abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor e.1)
    have h₂ := abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor e.2)
    refine T.disj i j (z i) (hz i hi _ (by simp) (by simp)) (hz j hj _ ?_ ?_) <;>
      rw [abs_lt] <;> constructor <;> linarith

/-- One triangle contains points `v + t w` with arbitrarily small `t > 0`. -/
theorem exists_frequently (T : Tiling ι) (v w : ℝ × ℝ) :
    ∃ i, ∃ᶠ t in 𝓝[>] (0 : ℝ), Covers (T.base i) (T.side i) (v + t • w) := by
  by_contra! H
  have fin := T.finite_near v (|w.1| + |w.2|)
  have h₁ := fin.eventually_all.2 fun i _ => H i
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := (gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨h, ht⟩, h0⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
  obtain ⟨i, hi⟩ := T.cover (v + t • w)
  have bd : ∀ r : ℝ, |t * r| ≤ |r| := fun r => by
    rw [abs_mul, abs_of_pos (Set.mem_Ioi.1 h0)]
    nlinarith [abs_nonneg r]
  refine h i ⟨_, ?_, ?_, hi⟩ hi
  · simpa using (bd w.1).trans (le_add_of_nonneg_right (abs_nonneg _))
  · simpa using (bd w.2).trans (le_add_of_nonneg_left (abs_nonneg _))

/-! ### Triangles near a point -/

/-- Near `v`, the triangle `j` contains the sector between the directions `s` and `s + 1`. -/
def Germ (T : Tiling ι) (v : ℝ × ℝ) (s : ZMod 6) (j : ι) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), Inner (T.base j) (T.side j) (v + t • (u s + u (s + 1)))

theorem Germ.unique (h : T.Germ v s i) (h' : T.Germ v s j) : i = j := by
  obtain ⟨t, h₁, h₂⟩ := (h.and h').exists
  exact T.disj i j _ h₁ h₂

theorem eventually_lt {a b : ℝ} (h : 0 < a) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a + t * b := by
  have : Tendsto (fun t : ℝ => a + t * b) (𝓝 0) (𝓝 (a + 0 * b)) :=
    Continuous.tendsto (by fun_prop) 0
  rw [zero_mul, add_zero] at this
  exact (this.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

/-- Barycentric coordinates change linearly. -/
theorem exists_direction (F : Frame) (w : ℝ × ℝ) : ∃ α β : ℝ, w = α • u F.d + β • u (F.d + sg F.c) ∧
    ∀ {n x a b c}, Bary F n x a b c → ∀ t : ℝ,
      Bary F n (x + t • w) (a + t * α) (b + t * β) (c + t * (-α - β)) := by
  obtain ⟨α, β, h⟩ := exists_coord F.d F.c w
  refine ⟨α, β, h, fun {n x a b c} hx t => ⟨by linear_combination hx.1, ?_⟩⟩
  rw [hx.2]
  nth_rw 1 [h]
  module

theorem germ_of_inner (h : Inner (T.base j) (T.side j) v) (s : ZMod 6) : T.Germ v s j := by
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := h
  obtain ⟨α, β, -, H⟩ := exists_direction (T.base j) (u s + u (s + 1))
  filter_upwards [eventually_lt ha (b := α), eventually_lt hb (b := β),
    eventually_lt hc (b := -α - β)] with t h₁ h₂ h₃
  exact ⟨_, _, _, h₁, h₂, h₃, H h t⟩

theorem germ_of_flag (h : T.Flag i ⟨v, s, true⟩) : T.Germ v s i := by
  have hn : (0 : ℝ) < T.side i := by linarith [T.side_pos i]
  filter_upwards [self_mem_nhdsWithin, eventually_lt hn (b := -2)] with t h₁ h₂
  exact h.inner.2 ⟨t, t, T.side i + t * (-2), h₁, h₁, h₂, by ring, by simp [sg]; module⟩

/-- A corner is not in the middle of two other points of the triangle. -/
theorem corner_extreme (h : T.Flag i ⟨v, s, true⟩) {w : ℝ × ℝ}
    (h₁ : Covers (T.base i) (T.side i) (v + w)) (h₂ : Covers (T.base i) (T.side i) (v - w)) :
    w = 0 := by
  obtain ⟨a, b, c, ha, hb, -, e⟩ := h.covers.1 h₁
  obtain ⟨a', b', c', ha', hb', -, e'⟩ := h.covers.1 h₂
  have key : (a + a') • u s + (b + b') • u (s + sg true) = (0 : ℝ) • u s +
      (0 : ℝ) • u (s + sg true) := by
    have h₁ := e.2
    have h₂ := e'.2
    simp only at h₁ h₂
    linear_combination (norm := module) -h₁ - h₂
  obtain ⟨k₁, k₂⟩ := coord_unique key
  obtain rfl : a = 0 := by linarith
  obtain rfl : b = 0 := by linarith
  simpa using e.2

/-- The three sectors to the left of the direction `d`. -/
def InHalf (d s : ZMod 6) : Prop := s = d ∨ s = d + 1 ∨ s = d + 2

instance (d s : ZMod 6) : Decidable (InHalf d s) := inferInstanceAs (Decidable (_ ∨ _))

theorem Half.germ (h : T.Half v d j) (hs : InHalf d s) : T.Germ v s j := by
  obtain ⟨p, a, c, ha, hc, hj, e⟩ := h
  have e₂ := u_two d true
  have e₃ := u_three d true
  have a₁ : sg true = 1 := rfl
  have a₂ : d + 2 * 1 = d + 2 := by ring
  have a₃ : d + 1 + 1 = d + 2 := by ring
  rw [a₁, a₂] at e₂ e₃
  rcases hs with rfl | rfl | rfl
  · filter_upwards [self_mem_nhdsWithin, eventually_lt ha (b := 1), eventually_lt hc (b := -2)]
      with t h₀ h₁ h₂
    refine hj.inner.2 ⟨_, t, _, h₁, h₀, h₂, by linear_combination e.1, ?_⟩
    rw [e.2]
    simp only [a₁]
    module
  · filter_upwards [self_mem_nhdsWithin, eventually_lt ha (b := -1), eventually_lt hc (b := -1)]
      with t h₀ h₁ h₂
    refine hj.inner.2 ⟨_, 2 * t, _, h₁, mul_pos two_pos h₀, h₂, by linear_combination e.1, ?_⟩
    rw [e.2, a₃, e₂]
    simp only [a₁]
    module
  · filter_upwards [self_mem_nhdsWithin, eventually_lt ha (b := -2), eventually_lt hc (b := 1)]
      with t h₀ h₁ h₂
    refine hj.inner.2 ⟨_, t, _, h₁, h₀, h₂, by linear_combination e.1, ?_⟩
    rw [e.2, e₃, e₂]
    simp only [a₁]
    module

/-- Points of the side on both sides of `v`. -/
theorem Half.along (h : T.Half v d j) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    Covers (T.base j) (T.side j) (v + t • u d) ∧ Covers (T.base j) (T.side j) (v - t • u d) := by
  obtain ⟨p, a, c, ha, hc, hj, e⟩ := h
  filter_upwards [eventually_lt ha (b := 1), eventually_lt hc (b := -1), eventually_lt ha (b := -1),
    eventually_lt hc (b := 1)] with t h₁ h₂ h₃ h₄
  exact ⟨hj.covers.2 ⟨_, 0, _, h₁.le, le_rfl, h₂.le, by linear_combination e.1,
      by rw [e.2]; module⟩,
    hj.covers.2 ⟨_, 0, _, h₃.le, le_rfl, h₄.le, by linear_combination e.1, by rw [e.2]; module⟩⟩

theorem u_ne_zero (d : ZMod 6) : u d ≠ 0 := by
  have h : ∀ d, ux d ≠ 0 ∨ uy d ≠ 0 := by decide +kernel
  intro e
  simp only [u, Prod.mk_eq_zero, Int.cast_eq_zero] at e
  exact (h d).elim (· e.1) (· e.2)

/-- No triangle has a corner in the three sectors taken by a side. -/
theorem Half.not_occ (h : T.Half v d j) (hs : InHalf d s) : ¬T.Occ ⟨v, s, true⟩ := by
  rintro ⟨i, hi⟩
  obtain rfl := (germ_of_flag hi).unique (h.germ hs)
  obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := (h.along.and self_mem_nhdsWithin).exists
  exact (smul_ne_zero (ne_of_gt ht) (u_ne_zero d)) (corner_extreme hi h₁ h₂)

/-- A point lies inside at most one side of a triangle. -/
theorem Half.direction (h : T.Half v d j) (h' : T.Half v e j) : d = e := by
  obtain ⟨t, ⟨⟨h₁, h₂⟩, h₃⟩, ht⟩ :=
    ((h'.along.and (h'.germ (s := e) (.inl rfl))).and self_mem_nhdsWithin).exists
  obtain ⟨p, a, c, ha, hc, hj, hv⟩ := h
  -- the second coordinate of a point of `j`, seen from the side of direction `d`
  have key : ∀ w : ℝ × ℝ, Covers (T.base j) (T.side j) (v + w) → 0 ≤ ux d * w.2 - uy d * w.1 := by
    intro w hw
    obtain ⟨a', b', c', -, hb', -, h'⟩ := hj.covers.1 hw
    have e₁ : w = (a' - a) • u d + b' • u (d + sg true) := by
      have h₁ := hv.2
      have h₂ := h'.2
      simp only at h₁ h₂
      linear_combination (norm := module) h₂ - h₁
    have e₂ : ∀ d, ux d * uy (d + sg true) - uy d * ux (d + sg true) = 1 := by decide +kernel
    have e₃ : (ux d * uy (d + sg true) - uy d * ux (d + sg true) : ℝ) = 1 := by exact_mod_cast e₂ d
    have : ux d * w.2 - uy d * w.1 = b' := by
      rw [e₁]
      simp only [u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination b' * e₃
    rwa [this]
  have k₁ := key _ h₁
  have k₂ := key (-(t • u e)) (by rwa [← sub_eq_add_neg])
  have k₃ := key _ (by
    obtain ⟨a, b, c, h₁, h₂, h₃, h⟩ := h₃
    exact ⟨a, b, c, h₁.le, h₂.le, h₃.le, h⟩)
  simp only [u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_neg, Prod.snd_neg] at k₁ k₂ k₃
  have l₁ : (0 : ℝ) ≤ det d e := by
    simp only [det, Int.cast_sub, Int.cast_mul]
    exact nonneg_of_mul_nonneg_right (by linarith) (Set.mem_Ioi.1 ht)
  have l₂ : (det d e : ℝ) ≤ 0 := by
    simp only [det, Int.cast_sub, Int.cast_mul]
    have := nonneg_of_mul_nonneg_right (a := t) (b := -(ux d * uy e - uy d * ux e : ℝ))
      (by linarith) (Set.mem_Ioi.1 ht)
    linarith
  have l₃ : (0 : ℝ) ≤ det d e + det d (e + 1) := by
    simp only [det, Int.cast_sub, Int.cast_mul]
    exact nonneg_of_mul_nonneg_right (by linarith) (Set.mem_Ioi.1 ht)
  have fin : ∀ d e, 0 ≤ det d e → det d e ≤ 0 → 0 ≤ det d e + det d (e + 1) → d = e := by
    decide +kernel
  exact fin d e (by exact_mod_cast l₁) (by exact_mod_cast l₂) (by exact_mod_cast l₃)

/-! ### The classification of corners -/

/-- In each sector at `v` there is a corner, or a triangle with `v` inside a side, or a triangle
with `v` in its interior. -/
theorem sector (T : Tiling ι) (v : ℝ × ℝ) (s : ZMod 6) : T.Occ ⟨v, s, true⟩ ∨
    (∃ d j, T.Half v d j ∧ InHalf d s) ∨ ∃ j, Inner (T.base j) (T.side j) v := by
  have nonneg : ∀ {a b : ℝ}, (∃ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ a + t * b) → 0 ≤ a := by
    intro a b h
    by_contra! ha
    obtain ⟨t, h₁, h₂⟩ := (h.and_eventually (eventually_lt (neg_pos.2 ha) (b := -b))).exists
    linarith
  obtain ⟨j, hj⟩ := T.exists_frequently v (u s + u (s + 1))
  have hn := T.side_pos j
  have a₁ : sg true = 1 := rfl
  obtain ⟨p, hp | hp⟩ := T.exists_flag j s
  · -- `j` points in the direction of the sector
    obtain ⟨a, b, c, h⟩ := exists_bary ⟨p, s, true⟩ (T.side j) v
    have coord : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ a + t * 1 ∧ 0 ≤ b + t * 1 ∧ 0 ≤ c + t * (-2) :=
      hj.mono fun t ht => by
        obtain ⟨a', b', c', ha, hb, hc, h'⟩ := hp.covers.1 ht
        obtain ⟨rfl, rfl, rfl⟩ := h'.unique (a' := a + t * 1) (b' := b + t * 1)
          (c' := c + t * (-2)) ⟨by linear_combination h.1, by rw [h.2]; simp only [a₁]; module⟩
        exact ⟨ha, hb, hc⟩
    have ha := nonneg (coord.mono fun t h => h.1)
    have hb := nonneg (coord.mono fun t h => h.2.1)
    have hc : 0 < c := by
      obtain ⟨t, h₁, h₂⟩ := (coord.and_eventually self_mem_nhdsWithin).exists
      linarith [h₁.2.2, Set.mem_Ioi.1 h₂]
    rcases ha.eq_or_lt with rfl | ha <;> rcases hb.eq_or_lt with rfl | hb
    · obtain rfl : v = p := by simpa using h.2
      exact .inl ⟨j, hp⟩
    · refine .inr (.inl ⟨s + 2 * sg true + 2 * sg true, j,
        ⟨_, _, _, hc, hb, hp.turn.turn, h.turn.turn⟩, ?_⟩)
      exact (by decide +kernel : ∀ s, InHalf (s + 2 * sg true + 2 * sg true) s) s
    · exact .inr (.inl ⟨s, j, ⟨p, a, c, ha, hc, hp, h⟩, .inl rfl⟩)
    · exact .inr (.inr ⟨j, hp.inner.2 ⟨a, b, c, ha, hb, hc, h⟩⟩)
  · -- `j` points the other way
    obtain ⟨a, b, c, h⟩ := exists_bary ⟨p, s + 3, true⟩ (T.side j) v
    have e₁ : ∀ s, ux (s + 3) = -ux s ∧ uy (s + 3) = -uy s := by decide +kernel
    have e₂ : ∀ s, u (s + 3) = -u s := fun s => by ext <;> simp [u, e₁]
    have e₃ : u (s + 3 + 1) = -u (s + 1) := by rw [← e₂]; congr 1; ring
    have coord : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ a + t * (-1) ∧ 0 ≤ b + t * (-1) ∧ 0 ≤ c + t * 2 :=
      hj.mono fun t ht => by
        obtain ⟨a', b', c', ha, hb, hc, h'⟩ := hp.covers.1 ht
        obtain ⟨rfl, rfl, rfl⟩ := h'.unique (a' := a + t * (-1)) (b' := b + t * (-1))
          (c' := c + t * 2)
          ⟨by linear_combination h.1, by rw [h.2]; simp only [a₁, e₂, e₃]; module⟩
        exact ⟨ha, hb, hc⟩
    have hc := nonneg (coord.mono fun t h => h.2.2)
    obtain ⟨ha, hb⟩ : 0 < a ∧ 0 < b := by
      obtain ⟨t, h₁, h₂⟩ := (coord.and_eventually self_mem_nhdsWithin).exists
      exact ⟨by linarith [h₁.1, Set.mem_Ioi.1 h₂], by linarith [h₁.2.1, Set.mem_Ioi.1 h₂]⟩
    rcases hc.eq_or_lt with rfl | hc
    · refine .inr (.inl ⟨s + 3 + 2 * sg true, j, ⟨_, _, _, hb, ha, hp.turn, h.turn⟩, ?_⟩)
      exact (by decide +kernel : ∀ s, InHalf (s + 3 + 2 * sg true) s) s
    · exact .inr (.inr ⟨j, hp.inner.2 ⟨a, b, c, ha, hb, hc, h⟩⟩)

/-- **Corners of a tiling.** A corner of one triangle is a corner of six triangles, or it lies
inside a side of one triangle and is a corner of three others. -/
theorem vertex (h : T.Occ ⟨v, s, true⟩) : (∀ e, T.Occ ⟨v, e, true⟩) ∨
    ∃ d j, T.Half v d j ∧ ∀ e, T.Occ ⟨v, e, true⟩ ↔ ¬InHalf d e := by
  obtain ⟨i, hi⟩ := h
  have cases : ∀ e, T.Occ ⟨v, e, true⟩ ∨ ∃ d j, T.Half v d j ∧ InHalf d e := by
    intro e
    rcases T.sector v e with h | h | ⟨j, hj⟩
    · exact .inl h
    · exact .inr h
    · obtain rfl := (germ_of_flag hi).unique (germ_of_inner hj s)
      obtain ⟨a, b, c, ha, -, -, h⟩ := hi.inner.1 hj
      obtain ⟨rfl, -⟩ := h.unique (a' := 0) (b' := 0) (c' := T.side i) ⟨by ring, by simp⟩
      exact absurd ha (lt_irrefl _)
  by_cases all : ∀ e, T.Occ ⟨v, e, true⟩
  · exact .inl all
  push Not at all
  obtain ⟨e₀, he₀⟩ := all
  obtain ⟨d, j, hd, -⟩ := (cases e₀).resolve_left he₀
  refine .inr ⟨d, j, hd, fun e => ⟨fun h h' => hd.not_occ h' h, fun h => ?_⟩⟩
  refine (cases e).resolve_right ?_
  rintro ⟨d', j', hd', he⟩
  have meet : ∀ d d' s e, ¬InHalf d s → ¬InHalf d' s → ¬InHalf d e → InHalf d' e →
      ∃ r, InHalf d r ∧ InHalf d' r := by decide +kernel
  obtain ⟨r, h₁, h₂⟩ := meet d d' s e (fun h => hd.not_occ h ⟨i, hi⟩)
    (fun h => hd'.not_occ h ⟨i, hi⟩) h he
  obtain rfl := (hd.germ h₁).unique (hd'.germ h₂)
  exact h (hd.direction hd' ▸ he)

end Tiling
end Repeats
