module

public import Repeats.Flags
public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Triangles that touch each other

If the flags near `F` are regular, then every triangle that has a point in common with the triangle
of `F` belongs to a flag `g F`, where `g` is one of finitely many words in `s` and `t`
(`Tiling.exists_word`). A set of triangles that contains with each triangle all those that touch it
on a line contains all triangles that meet the line (`Tiling.all_on_line`), and the same holds for
a segment (`Tiling.all_on_segment`).
-/

@[expose] public section

namespace Repeats
namespace Tiling
open Flags Filter Topology
variable {ι : Type*} {T : Tiling ι} {i j : ι} {p : ℝ × ℝ}

/-- The point `p` lies in the closed triangle `i`. -/
def Mem (T : Tiling ι) (i : ι) (p : ℝ × ℝ) : Prop := Covers (T.base i) (T.side i) p

/-- Products of at most `n` factors `s`, `t` and their inverses. -/
noncomputable def words (T : Tiling ι) : ℕ → Set (Equiv.Perm T.Flags)
  | 0 => {1}
  | n + 1 => Set.image2 (· * ·) {1, T.s, T.s⁻¹, T.t, T.t⁻¹} (words T n)

theorem finite_words (T : Tiling ι) (n : ℕ) : (T.words n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton 1
  | succ n ih => exact Set.Finite.image2 _ (by simp) ih

theorem one_mem_words (T : Tiling ι) (n : ℕ) : 1 ∈ T.words n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨1, by simp, 1, ih, one_mul 1⟩

theorem mul_mem_words {m n : ℕ} {g h : Equiv.Perm T.Flags} (hg : g ∈ T.words m)
    (hh : h ∈ T.words n) : g * h ∈ T.words (m + n) := by
  induction m generalizing g with
  | zero =>
    obtain rfl : g = 1 := hg
    rwa [one_mul, zero_add]
  | succ m ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    rw [show m + 1 + n = m + n + 1 by omega]
    exact ⟨a, ha, b * h, ih hb, (mul_assoc a b h).symm⟩

theorem words_mono {m n : ℕ} (h : m ≤ n) : T.words m ⊆ T.words n := by
  intro g hg
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using mul_mem_words hg (T.one_mem_words k)

theorem s_mem : T.s ∈ T.words 1 := ⟨T.s, by simp, 1, rfl, mul_one _⟩
theorem t_mem : T.t ∈ T.words 1 := ⟨T.t, by simp, 1, rfl, mul_one _⟩
theorem s_inv_mem : T.s⁻¹ ∈ T.words 1 := ⟨T.s⁻¹, by simp, 1, rfl, mul_one _⟩
theorem r_mem : T.r ∈ T.words 2 := mul_mem_words s_inv_mem t_mem

/-- A triangle and one of its flags at a given corner. -/
theorem exists_flags (T : Tiling ι) (i : ι) : ∃ F : T.Flags, F.tile = i := by
  obtain ⟨p, h | h⟩ := T.exists_flag i 0
  · exact ⟨Flags.mk _ _ ⟨i, h⟩, tile_mk h⟩
  · exact ⟨Flags.mk _ _ ⟨i, h⟩, tile_mk h⟩

/-- The three flags of a triangle. -/
theorem eq_of_tile_eq {F G : T.Flags} (h : F.tile = G.tile) :
    G = F ∨ G = T.s F ∨ G = T.s (T.s F) := by
  have h₁ := F.flag_tile
  have h₂ := G.flag_tile
  rw [← h] at h₂
  -- both frames belong to the triangle; those to the left are the turns of each other
  have key : ∀ B : Frame, F.1 ∈ flags B (T.side F.tile) → G.1 ∈ flags B (T.side F.tile) →
      G.1 = F.1 ∨ G.1 = F.1.turn F.len ∨ G.1 = (F.1.turn F.len).turn F.len := by
    intro B hF hG
    have hF' := mem_flags_symm hF
    have hFc := F.2.2
    have hGc := G.2.2
    have trans : G.1 ∈ flags F.1 (T.side F.tile) := by
      simp only [flags, Set.mem_insert_iff, Set.mem_singleton_iff] at hG
      rcases hG with e | e | e | e | e | e <;> rw [e]
      · exact hF'
      · exact turn_mem_flags hF'
      · exact turn_mem_flags (turn_mem_flags hF')
      · exact flip_mem_flags hF'
      · exact flip_mem_flags (turn_mem_flags hF')
      · exact flip_mem_flags (turn_mem_flags (turn_mem_flags hF'))
    simp only [flags, Set.mem_insert_iff, Set.mem_singleton_iff] at trans
    rcases trans with e | e | e | e | e | e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    all_goals
      rw [e] at hGc
      simp [Frame.flip, Frame.turn, hFc] at hGc
  rcases key _ h₁ h₂ with e | e | e
  · exact .inl (Subtype.ext e)
  · exact .inr (.inl (Subtype.ext e))
  · refine .inr (.inr (Subtype.ext ?_))
    rw [e]
    change _ = (F.1.turn F.len).turn F.next.len
    have : F.next.len = F.len := len_next F
    rw [this]

/-- A point of a triangle is an inner point or lies on one of the sides. -/
theorem Mem.cases (h : T.Mem i p) : Inner (T.base i) (T.side i) p ∨
    ∃ F : T.Flags, F.tile = i ∧ ∃ q : ℝ, 0 ≤ q ∧ q < F.len ∧ p = F.pt + q • u F.dir := by
  obtain ⟨F, rfl⟩ := T.exists_flags i
  have hn : (0 : ℝ) < T.side F.tile := by linarith [T.side_pos F.tile]
  obtain ⟨a, b, c, ha, hb, hc, e⟩ := F.flag_tile.covers.1 h
  -- a point on a side `G`, given by its barycentric coordinates
  have side : ∀ (G : T.Flags) (a c : ℝ), G.tile = F.tile → 0 ≤ a → 0 < c →
      Bary G.1 (T.side F.tile) p a 0 c → ∃ G : T.Flags, G.tile = F.tile ∧
        ∃ q : ℝ, 0 ≤ q ∧ q < G.len ∧ p = G.pt + q • u G.dir := by
    intro G a c hG ha hc e
    refine ⟨G, hG, a, ha, ?_, by simpa [Flags.pt, Flags.dir] using e.2⟩
    rw [Flags.len, hG, ← e.1]
    linarith
  have l₁ : (T.s F).1 = F.1.turn (T.side F.tile) := rfl
  have l₂ : (T.s (T.s F)).1 = (F.1.turn (T.side F.tile)).turn (T.side F.tile) := by
    change (F.1.turn F.len).turn F.next.len = _
    have : F.next.len = F.len := len_next F
    rw [this, Flags.len]
  have t₁ : (T.s F).tile = F.tile := T.tile_s F
  have t₂ : (T.s (T.s F)).tile = F.tile := by rw [tile_s, tile_s]
  have e₁ : Bary (T.s F).1 (T.side F.tile) p b c a := l₁ ▸ e.turn
  have e₂ : Bary (T.s (T.s F)).1 (T.side F.tile) p c a b := l₂ ▸ e.turn.turn
  rcases hb.eq_or_lt with rfl | hb'
  · rcases hc.eq_or_lt with rfl | hc'
    · refine .inr (side _ 0 a t₁ le_rfl ?_ e₁)
      have := e.1; linarith
    · exact .inr (side F a c rfl ha hc' e)
  rcases hc.eq_or_lt with rfl | hc'
  · rcases ha.eq_or_lt with rfl | ha'
    · exact .inr (side _ 0 b t₂ le_rfl hb' e₂)
    · exact .inr (side _ b a t₁ hb ha' e₁)
  rcases ha.eq_or_lt with rfl | ha'
  · exact .inr (side _ c b t₂ hc hb' e₂)
  · exact .inl (F.flag_tile.inner.2 ⟨a, b, c, ha', hb', hc', e⟩)

/-- A point strictly inside a side. -/
theorem half_of_side {F : T.Flags} {q : ℝ} (h₀ : 0 < q) (h₁ : q < F.len) :
    T.Half (F.pt + q • u F.dir) F.dir F.tile := F.flag.half h₀ h₁

/-- Different triangles do not have a common point that is an inner point of one of them. -/
theorem not_inner (hij : i ≠ j) (hi : Inner (T.base i) (T.side i) p) : ¬T.Mem j p := by
  intro hj
  rcases hj.cases with h | ⟨F, rfl, q, hq, hq', rfl⟩
  · exact hij (T.disj _ _ _ hi h)
  · rcases hq.eq_or_lt with rfl | hq
    · rw [zero_smul, add_zero] at hi
      exact hij ((germ_of_inner hi F.dir).unique (germ_of_flag F.flag))
    · exact hij ((germ_of_inner hi F.dir).unique ((half_of_side hq hq').germ (.inl rfl)))

theorem flag_mem (F : T.Flags) {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ F.len) :
    T.Mem F.tile (F.pt + q • u F.dir) :=
  F.flag.covers.2 ⟨q, 0, F.len - q, h₀, le_rfl, by linarith, by unfold Flags.len; ring, by simp⟩

/-- A triangle contains the corner of its flag. -/
theorem mem_pt (F : T.Flags) : T.Mem F.tile F.pt := by
  simpa using flag_mem F le_rfl (Nat.cast_nonneg (T.side F.tile))

/-- If two triangles touch, then a corner of one of them lies in the other one. -/
theorem exists_corner (hij : i ≠ j) (hi : T.Mem i p) (hj : T.Mem j p) :
    (∃ F : T.Flags, F.tile = i ∧ T.Mem j F.pt) ∨ ∃ F : T.Flags, F.tile = j ∧ T.Mem i F.pt := by
  rcases hi.cases with h | ⟨F, rfl, q, hq, hq', rfl⟩
  · exact absurd hj (not_inner hij h)
  rcases hj.cases with h | ⟨G, rfl, q₁, hq₁, hq₁', e⟩
  · exact absurd hi (not_inner hij.symm h)
  rcases hq.eq_or_lt with rfl | hq
  · exact .inl ⟨F, rfl, by simpa using hj⟩
  rcases hq₁.eq_or_lt with rfl | hq₁
  · exact .inr ⟨G, rfl, by rw [e] at hi; simpa using hi⟩
  -- the two sides lie on the same line in opposite directions
  have hF := half_of_side hq hq'
  have hG := half_of_side hq₁ hq₁'
  rw [← e] at hG
  have hd : G.dir = F.dir + 3 := (by decide +kernel : ∀ d e, (∀ r, ¬(InHalf d r ∧ InHalf e r)) →
    e = d + 3) _ _ fun r hr => hij ((hF.germ hr.1).unique (hG.germ hr.2))
  rw [hd, u_add_three] at e
  have e' : F.pt = G.pt - (q + q₁) • u F.dir := by
    linear_combination (norm := module) e
  by_cases h : q + q₁ ≤ G.len
  · refine .inl ⟨F, rfl, ?_⟩
    have := flag_mem G (by linarith) h
    rw [hd, u_add_three] at this
    rw [e']
    simpa [sub_eq_add_neg] using this
  · refine .inr ⟨T.s G, tile_s G, ?_⟩
    have h₁ : (T.s G).pt = G.pt + G.len • u G.dir := rfl
    have := flag_mem F (q := q + q₁ - G.len) (by linarith) (by linarith)
    rw [h₁, hd, u_add_three]
    convert this using 1
    rw [e']; module

/-- Where not six triangles meet, all flags at the point are rotations of one of them. -/
theorem eq_of_pt_eq {F G : T.Flags} (h : ¬T.Six F.pt) (hG : G.pt = F.pt) :
    G ∈ ({F, T.t F, T.t (T.t F)} : Set T.Flags) := by
  obtain ⟨e, he⟩ := occ_iff_of_not_six h
  have d₀ := (he _).1 ⟨_, F.flag⟩
  have d₁ := dir_rotate F
  have d₁' := (he (T.t F).dir).1 ⟨_, by simpa only [pt_t] using (T.t F).flag⟩
  have d₂ := dir_rotate (T.t F)
  have d₂' := (he (T.t (T.t F)).dir).1 ⟨_, by simpa only [pt_t] using (T.t (T.t F)).flag⟩
  have d₃ := (he G.dir).1 ⟨_, hG ▸ G.flag⟩
  have := (by decide +kernel : ∀ e d₀ d₁ d₂ d₃ : ZMod 6,
    InHalf e d₀ → (d₁ = d₀ - 1 ∨ d₁ = d₀ + 2) → InHalf e d₁ →
    (d₂ = d₁ - 1 ∨ d₂ = d₁ + 2) → InHalf e d₂ → InHalf e d₃ → d₃ = d₀ ∨ d₃ = d₁ ∨ d₃ = d₂)
      e _ _ _ _ d₀ d₁ d₁' d₂ d₂' d₃
  rcases this with h | h | h
  · exact .inl (ext' hG h)
  · exact .inr (.inl (ext' (by rw [hG, pt_t]) h))
  · exact .inr (.inr (ext' (by rw [hG, pt_t, pt_t]) h))

/-- The triangles at a corner of regular flags. -/
theorem corner_cases {F : T.Flags} (h₀ : ¬T.Six F.pt)
    (h : ∀ G ∈ ({F, T.t F, T.t (T.t F)} : Set T.Flags), T.Cycle G) (hj : T.Mem j F.pt) :
    ∃ G ∈ ({F, T.t F, T.t (T.t F)} : Set T.Flags), j = G.tile ∨ j = (T.r (T.r G)).tile := by
  obtain ⟨e, he⟩ := occ_iff_of_not_six h₀
  have all : ∀ G : T.Flags, G.pt = F.pt → G ∈ ({F, T.t F, T.t (T.t F)} : Set T.Flags) :=
    fun G => eq_of_pt_eq h₀
  rcases hj.cases with h' | ⟨G, rfl, q, hq, hq', e'⟩
  · exact ⟨F, .inl rfl, .inl ((germ_of_inner h' F.dir).unique (germ_of_flag F.flag))⟩
  rcases hq.eq_or_lt with rfl | hq
  · exact ⟨G, all G (by simpa using e'.symm), .inl rfl⟩
  -- the point lies inside a side of `G`; one of the three flags continues this side
  have hG := half_of_side hq hq'
  rw [← e'] at hG
  let f : T.Flags := Flags.mk F.pt e ((he e).2 (.inl rfl))
  have hf := all f rfl
  have hopp : ¬T.Occ f.1.opp := by
    rw [← occ_flip]
    have : f.1.opp.flip = ⟨F.pt, e - 1, true⟩ := by
      simp [f, Flags.mk, Frame.opp, Frame.flip, sg, sub_eq_add_neg]
    rw [this, he]
    exact (by decide +kernel : ∀ e : ZMod 6, ¬(e - 1 = e ∨ e - 1 = e + 1 ∨ e - 1 = e + 2)) e
  obtain ⟨d, hd⟩ := (h f hf).half hopp
  have n₁ : ∀ r, InHalf G.dir r → ¬(r = e ∨ r = e + 1 ∨ r = e + 2) := fun r hr h =>
    hG.not_occ hr ((he r).2 h)
  have n₂ : ∀ r, InHalf d r → ¬(r = e ∨ r = e + 1 ∨ r = e + 2) := fun r hr h =>
    hd.not_occ hr ((he r).2 h)
  obtain ⟨r, hr₁, hr₂⟩ := (by decide +kernel : ∀ d₁ d₂ e,
    (∀ r, InHalf d₁ r → ¬(r = e ∨ r = e + 1 ∨ r = e + 2)) →
    (∀ r, InHalf d₂ r → ¬(r = e ∨ r = e + 1 ∨ r = e + 2)) → ∃ r, InHalf d₁ r ∧ InHalf d₂ r)
    _ _ e n₁ n₂
  exact ⟨f, hf, .inr ((hG.germ hr₁).unique (hd.germ hr₂))⟩

/-- All flags near `F` are regular. -/
def Clean (T : Tiling ι) (F : T.Flags) : Prop := ∀ g ∈ T.words 12, T.Good (g F)

/-- **Triangles that touch are near each other in terms of `s` and `t`.** -/
theorem exists_word {F : T.Flags} (hF : T.Clean F) (hi : T.Mem F.tile p) (hj : T.Mem j p) :
    ∃ g ∈ T.words 8, (g F).tile = j := by
  by_cases hij : F.tile = j
  · exact ⟨1, T.one_mem_words 8, hij⟩
  have good : ∀ {n}, n ≤ 12 → ∀ g ∈ T.words n, T.Good (g F) := fun h g hg => hF g (words_mono h hg)
  -- the flags of the triangle
  have turn : ∀ G : T.Flags, G.tile = F.tile → ∃ g ∈ T.words 2, g F = G := by
    intro G hG
    rcases eq_of_tile_eq hG.symm with rfl | rfl | rfl
    · exact ⟨1, T.one_mem_words 2, rfl⟩
    · exact ⟨T.s, words_mono (by norm_num) s_mem, rfl⟩
    · exact ⟨T.s * T.s, mul_mem_words s_mem s_mem, rfl⟩
  -- all triangles at a corner of a flag `g F`
  have corner : ∀ {n}, n ≤ 4 → ∀ g ∈ T.words n, ∀ k, T.Mem k (g F).pt →
      ∃ h ∈ T.words (n + 6), (h F).tile = k := by
    intro n hn g hg k hk
    have h₁ : T.t * g ∈ T.words (1 + n) := mul_mem_words t_mem hg
    have h₂ : T.t * (T.t * g) ∈ T.words (1 + (1 + n)) := mul_mem_words t_mem h₁
    have hw : ∀ G ∈ ({g F, T.t (g F), T.t (T.t (g F))} : Set T.Flags),
        ∃ h ∈ T.words (n + 2), h F = G := by
      rintro G (rfl | rfl | rfl)
      · exact ⟨g, words_mono (by omega) hg, rfl⟩
      · exact ⟨_, words_mono (by omega) h₁, rfl⟩
      · exact ⟨_, words_mono (by omega) h₂, rfl⟩
    obtain ⟨G, hG, h⟩ := corner_cases (good (by omega) g hg).2 (fun G hG => by
      obtain ⟨h, hh, rfl⟩ := hw G hG
      exact (good (by omega) h hh).1.cycle) hk
    obtain ⟨h', hh, rfl⟩ := hw G hG
    rcases h with rfl | rfl
    · exact ⟨h', words_mono (by omega) hh, rfl⟩
    · refine ⟨T.r * (T.r * h'), words_mono (by omega)
        (mul_mem_words r_mem (mul_mem_words r_mem hh)), rfl⟩
  rcases exists_corner hij hi hj with ⟨G, hG, hm⟩ | ⟨G, rfl, hm⟩
  · obtain ⟨g, hg, rfl⟩ := turn G hG
    obtain ⟨h, hh, e⟩ := corner (by omega) g hg j hm
    exact ⟨h, hh, e⟩
  · -- a corner of the other triangle lies on a side of the first one
    rcases hm.cases with h | ⟨H, hH, q, hq, hq', e⟩
    · exact absurd (by simpa using flag_mem G le_rfl (by unfold Flags.len; positivity))
        (not_inner hij h)
    obtain ⟨g, hg, rfl⟩ := turn H hH
    have hG : T.Mem G.tile G.pt := by
      simpa using flag_mem G le_rfl (by unfold Flags.len; positivity)
    rcases hq.eq_or_lt with rfl | hq
    · rw [zero_smul, add_zero] at e
      obtain ⟨h, hh, e⟩ := corner (by omega) g hg G.tile (e ▸ hG)
      exact ⟨h, hh, e⟩
    · have e' := (good (by omega) g hg).1.cycle.inside q hq hq' G.dir (e ▸ ⟨_, G.flag⟩)
      -- the corner is the one in the middle of the segment
      have h₀ : T.r * g ∈ T.words (2 + 2) := mul_mem_words r_mem hg
      rcases eq_of_pt_eq (F := (T.r * g) F) (good (by omega) _ h₀).2 (e.trans e') with
        rfl | rfl | rfl
      · exact ⟨_, words_mono (by omega) h₀, rfl⟩
      · exact ⟨_, words_mono (by omega) (mul_mem_words t_mem h₀), rfl⟩
      · exact ⟨_, words_mono (by omega) (mul_mem_words t_mem (mul_mem_words t_mem h₀)), rfl⟩

/-! ### Along a line -/

/-- Near a point there are only triangles that contain the point. -/
theorem eventually_mem (T : Tiling ι) (p w : ℝ × ℝ) :
    ∀ᶠ q in 𝓝 (0 : ℝ), ∀ j, T.Mem j (p + q • w) → T.Mem j p := by
  have fin := T.finite_near p (|w.1| + |w.2|)
  -- a triangle that does not contain `p` stays away from `p`
  have away : ∀ j, ¬T.Mem j p → ∀ᶠ q in 𝓝 (0 : ℝ), ¬T.Mem j (p + q • w) := by
    intro j hj
    obtain ⟨a, b, c, h⟩ := exists_bary (T.base j) (T.side j) p
    obtain ⟨α, β, -, H⟩ := exists_direction (T.base j) w
    have neg : a < 0 ∨ b < 0 ∨ c < 0 := by
      by_contra! h'
      exact hj ⟨a, b, c, h'.1, h'.2.1, h'.2.2, h⟩
    have near : ∀ {a α : ℝ}, a < 0 → ∀ᶠ q in 𝓝 (0 : ℝ), a + q * α < 0 := by
      intro a α ha
      have : Tendsto (fun q : ℝ => a + q * α) (𝓝 0) (𝓝 (a + 0 * α)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [zero_mul, add_zero] at this
      exact this.eventually (gt_mem_nhds ha)
    rcases neg with hn | hn | hn
    · filter_upwards [near hn (α := α)] with q hq
      rintro ⟨a', b', c', h₁, h₂, h₃, h'⟩
      linarith [((H h q).unique h').1]
    · filter_upwards [near hn (α := β)] with q hq
      rintro ⟨a', b', c', h₁, h₂, h₃, h'⟩
      linarith [((H h q).unique h').2.1]
    · filter_upwards [near hn (α := -α - β)] with q hq
      rintro ⟨a', b', c', h₁, h₂, h₃, h'⟩
      linarith [((H h q).unique h').2.2]
  have h₁ : ∀ᶠ q in 𝓝 (0 : ℝ), ∀ j ∈ {i | ∃ x : ℝ × ℝ, |x.1 - p.1| ≤ |w.1| + |w.2| ∧
      |x.2 - p.2| ≤ |w.1| + |w.2| ∧ Covers (T.base i) (T.side i) x},
      T.Mem j (p + q • w) → T.Mem j p := by
    refine fin.eventually_all.2 fun j _ => ?_
    by_cases hj : T.Mem j p
    · exact Eventually.of_forall fun _ _ => hj
    · exact (away j hj).mono fun q hq h => absurd h hq
  have h₂ : ∀ᶠ q in 𝓝 (0 : ℝ), |q| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with q hq
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
    exact hq.le
  filter_upwards [h₁, h₂] with q hq hq' j hj
  have bd : ∀ r : ℝ, |q * r| ≤ |r| := fun r => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg r) hq'
  refine hq j ⟨_, ?_, ?_, hj⟩ hj
  · simpa using (bd w.1).trans (le_add_of_nonneg_right (abs_nonneg _))
  · simpa using (bd w.2).trans (le_add_of_nonneg_left (abs_nonneg _))

/-- If a set of triangles contains one triangle that meets a path on a line, and with each triangle
all those that touch it in a point of the path, then it contains all triangles that meet the
path. -/
theorem all_on_path {A : Set ι} (p w : ℝ × ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ q : ℝ, ∀ i ∈ A, ∀ j, T.Mem i (p + f q • w) → T.Mem j (p + f q • w) → j ∈ A)
    (hi : i ∈ A) {q₀ : ℝ} (hq₀ : T.Mem i (p + f q₀ • w)) {q₁ : ℝ} (hj : T.Mem j (p + f q₁ • w)) :
    j ∈ A := by
  set S : Set ℝ := {q | ∃ i ∈ A, T.Mem i (p + f q • w)}
  have shift : ∀ q : ℝ, ∀ᶠ q' in 𝓝 q, ∀ j, T.Mem j (p + f q' • w) → T.Mem j (p + f q • w) := by
    intro q
    have h₁ := T.eventually_mem (p + f q • w) w
    have h₂ : Tendsto (fun q' : ℝ => f q' - f q) (𝓝 q) (𝓝 0) := by
      have : Tendsto (fun q' : ℝ => f q' - f q) (𝓝 q) (𝓝 (f q - f q)) :=
        (hf.sub continuous_const).tendsto q
      rwa [sub_self] at this
    filter_upwards [h₂.eventually h₁] with q' hq' j hj
    refine hq' j ?_
    convert hj using 1
    module
  have clopen : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro q hq
      filter_upwards [shift q] with q' hq'
      rintro ⟨i, hi, hm⟩
      exact hq ⟨i, hi, hq' i hm⟩
    · rw [isOpen_iff_mem_nhds]
      rintro q ⟨i, hi, hm⟩
      filter_upwards [shift q] with q' hq'
      obtain ⟨j, hj⟩ := T.cover (p + f q' • w)
      exact ⟨j, h q i hi j hm (hq' j hj), hj⟩
  have : S = Set.univ := clopen.eq_univ ⟨q₀, i, hi, hq₀⟩
  obtain ⟨k, hk, hm⟩ : q₁ ∈ S := this ▸ Set.mem_univ q₁
  exact h q₁ k hk j hm hj

/-- If a set of triangles contains one triangle that meets a line, and with each triangle all those
that touch it in a point of the line, then it contains all triangles that meet the line. -/
theorem all_on_line {A : Set ι} (p w : ℝ × ℝ)
    (h : ∀ q : ℝ, ∀ i ∈ A, ∀ j, T.Mem i (p + q • w) → T.Mem j (p + q • w) → j ∈ A)
    (hi : i ∈ A) {q₀ : ℝ} (hq₀ : T.Mem i (p + q₀ • w)) {q₁ : ℝ} (hj : T.Mem j (p + q₁ • w)) :
    j ∈ A :=
  all_on_path p w continuous_id h hi hq₀ hj

/-- The same for a segment. -/
theorem all_on_segment {A : Set ι} (p w : ℝ × ℝ) {q₀ q₁ : ℝ} (hq : q₀ ≤ q₁)
    (h : ∀ q : ℝ, q₀ ≤ q → q ≤ q₁ → ∀ i ∈ A, ∀ j, T.Mem i (p + q • w) → T.Mem j (p + q • w) →
      j ∈ A)
    (hi : i ∈ A) (hq₀ : T.Mem i (p + q₀ • w)) (hj : T.Mem j (p + q₁ • w)) : j ∈ A := by
  refine all_on_path p w (f := fun q => max q₀ (min q q₁))
    (continuous_const.max (continuous_id.min continuous_const))
    (fun q => h _ (le_max_left _ _) (max_le hq (min_le_right _ _))) hi (q₀ := q₀) ?_ (q₁ := q₁) ?_
  · rwa [min_eq_left hq, max_self]
  · rwa [min_self, max_eq_right hq]

end Tiling
end Repeats
