module

public import Repeats.Descent
import Mathlib.Data.Fintype.Prod

/-!
# Regular segments

Suppose that only finitely many pairs of triangles share a side. Then there are finitely many points
where six triangles meet, and apart from finitely many triangles every side lies in a *regular*
segment: one long triangle on one side of it and two short ones on the other, and both ends lie
inside sides of other directions (`Tiling.regular_segments`). This is Lemma 9.
-/

@[expose] public section

namespace Repeats
namespace Tiling
variable {ι : Type*} {T : Tiling ι} {i j k : ι} {F G : Frame}

/-- A regular segment, starting at the corner of `G`: the triangle `L` on one side and the triangles
`R`, `R'` on the other. Its ends lie inside sides of other directions. -/
structure Regular (T : Tiling ι) (L R R' : ι) (G : Frame) : Prop where
  long : T.Flag L G
  first : T.Flag R G.opp
  second : T.Flag R' (G.opp.adv (T.side R))
  sum : T.side R + T.side R' = T.side L
  start : ∃ d j, T.Half G.v d j ∧ d ≠ G.d ∧ d ≠ G.d + 3
  stop : ∃ d j, T.Half (G.v + (T.side L : ℝ) • u G.d) d j ∧ d ≠ G.d ∧ d ≠ G.d + 3

/-- The side `F` of the triangle `i` lies in a regular segment. -/
def InRegular (T : Tiling ι) (i : ι) (F : Frame) : Prop :=
  ∃ L R R' G, T.Regular L R R' G ∧
    (i = L ∧ (F = G ∨ F = G.rev (T.side L)) ∨
      i = R ∧ (F = G.opp ∨ F = G.opp.rev (T.side R)) ∨
      i = R' ∧ (F = G.opp.adv (T.side R) ∨ F = (G.opp.adv (T.side R)).rev (T.side R')))

/-- Six triangles meet at `v`. -/
def Six (T : Tiling ι) (v : ℝ × ℝ) : Prop := ∀ F : Frame, F.v = v → T.Occ F

/-- The triangles of `A` and those that meet one of them at a corner, along the same line, on the
other side of the line or straight on. -/
def nbhd (T : Tiling ι) (A : Set ι) : Set ι :=
  {i | i ∈ A ∨ ∃ k ∈ A, ∃ G, T.Flag k G ∧ (T.Flag i G.opp ∨ T.Flag i ⟨G.v, G.d + 3, !G.c⟩)}

theorem finite_flag (T : Tiling ι) (F : Frame) : {i | T.Flag i F}.Finite :=
  Set.Subsingleton.finite fun _ h _ h' => h.unique h'

theorem finite_nbhd {A : Set ι} (h : A.Finite) : (T.nbhd A).Finite := by
  refine (h.union (h.biUnion fun k _ => (flags_finite (T.base k) (T.side k)).biUnion fun G _ =>
    (T.finite_flag G.opp).union (T.finite_flag ⟨G.v, G.d + 3, !G.c⟩))).subset ?_
  rintro i (hi | ⟨k, hk, G, hG, hi⟩)
  · exact .inl hi
  · exact .inr (Set.mem_biUnion hk (Set.mem_biUnion hG hi))

theorem subset_nbhd (A : Set ι) : A ⊆ T.nbhd A := fun _ => .inl

theorem mem_nbhd_opp {A : Set ι} (hk : k ∈ A) (h : T.Flag k F) (hi : T.Flag i F.opp) :
    i ∈ T.nbhd A := .inr ⟨k, hk, F, h, .inl hi⟩

/-- The triangle before `k` on the same line. -/
theorem mem_nbhd_adv {A : Set ι} (hi : T.Flag i F) (hk : k ∈ A)
    (h : T.Flag k (F.adv (T.side i))) : i ∈ T.nbhd A := by
  refine .inr ⟨k, hk, _, h, .inr ?_⟩
  have := hi.rev
  rwa [rev_eq] at this

theorem finite_marked (fin : {F | T.Final F}.Finite) : {i | T.Marked i}.Finite := by
  refine ((finite_sources fin).biUnion fun G _ => T.finite_flag G.opp).subset ?_
  rintro i ⟨G, hG, hi⟩
  exact Set.mem_biUnion hG hi

/-- There are finitely many points where six triangles meet. -/
theorem finite_six (fin : {F | T.Final F}.Finite) : {v | T.Six v}.Finite := by
  refine ((finite_sources fin).image Frame.v).subset fun v hv => ?_
  obtain ⟨F, hF, e⟩ := source_of_six hv
  exact ⟨F, hF, e⟩

/-- Two triangles start together on different sides of a line, and `i` is shorter. If no marked
triangle is near, then the next triangle after `i` ends together with `j`. -/
theorem Flag.next_ends (hi : T.Flag i F) (hj : T.Flag j F.opp) (hlt : T.side i < T.side j) :
    (∃ k, T.Flag k (F.adv (T.side i)) ∧ T.side i + T.side k = T.side j) ∨
      i ∈ T.nbhd {k | T.Marked k} ∨ j ∈ T.nbhd {k | T.Marked k} := by
  have pos : ∀ l, (0 : ℝ) < T.side l := fun l => by exact_mod_cast T.one_le l
  obtain ⟨⟨k, hk⟩, hk'⟩ := hi.next (hj.short hlt)
  -- the end of `k`, seen from the start of the segment
  have end_k : ((F.adv (T.side i)).rev (T.side k)).opp =
      ⟨F.v + ((T.side i : ℝ) + T.side k) • u F.d, F.d + 3, F.c⟩ := by
    simp only [rev_eq, Frame.adv, Frame.opp, Bool.not_not, add_smul, add_assoc]
  rcases lt_trichotomy (T.side i + T.side k) (T.side j) with h | h | h
  · -- `k` ends inside the side of `j`
    refine .inr (.inl (mem_nbhd_adv hi (hk.marked_of_middle hk' ?_) hk))
    rw [end_k]
    have := (hj.inside (add_pos (pos i) (pos k)) (by exact_mod_cast h)).2
    simpa [Frame.opp] using this
  · exact .inl ⟨k, hk, h⟩
  · -- `j` ends inside the side of `k`, and `l` comes after `j`
    have h₁ : ¬T.Occ (F.opp.rev (T.side j)).opp := by
      have h₀ : (T.side j : ℝ) < T.side i + T.side k := by exact_mod_cast h
      have := (hk.inside (a := T.side j - T.side i) (sub_pos.2 (by exact_mod_cast hlt))
        (by linarith)).2
      rw [rev_eq]
      simpa [Frame.opp, Frame.adv, add_assoc, ← add_smul] using this
    obtain ⟨⟨l, hl⟩, hl'⟩ := hj.next h₁
    have end_l : ((F.opp.adv (T.side j)).rev (T.side l)).opp =
        ⟨F.v + ((T.side j : ℝ) + T.side l) • u F.d, F.d + 3, !F.c⟩ := by
      simp only [rev_eq, Frame.adv, Frame.opp, Bool.not_not, add_smul, add_assoc]
    rcases lt_trichotomy (T.side j + T.side l) (T.side i + T.side k) with h' | h' | h'
    · refine .inr (.inr (mem_nbhd_adv hj (hl.marked_of_middle hl' ?_) hl))
      rw [end_l]
      have e : (T.side i : ℝ) + (T.side j + T.side l - T.side i) = T.side j + T.side l := by ring
      have := (hk.inside (a := T.side j + T.side l - T.side i)
        (by have := pos l; have : (T.side i : ℝ) < T.side j := by exact_mod_cast hlt
            linarith)
        (by have : (T.side j + T.side l : ℝ) < T.side i + T.side k := by exact_mod_cast h'
            linarith)).2
      simpa only [Frame.adv, add_assoc, ← add_smul, e] using this
    · -- two triangles on each side
      refine .inr (.inl (mem_nbhd_adv hi (hk.rev.marked_of_two (j := l) ?_ (by omega) ?_) hk))
      · have e : ((T.side i : ℝ) + T.side k) = T.side j + T.side l := by exact_mod_cast h'.symm
        rw [end_k, e]
        have := hl.rev
        rw [rev_eq] at this
        simpa [Frame.adv, Frame.opp, add_smul, add_assoc] using this
      · rwa [rev_rev]
    · refine .inr (.inl (mem_nbhd_adv hi (hk.marked_of_middle hk' ?_) hk))
      rw [end_k]
      have e : (T.side j : ℝ) + (T.side i + T.side k - T.side j) = T.side i + T.side k := by ring
      have := (hl.inside (a := T.side i + T.side k - T.side j)
        (sub_pos.2 (by exact_mod_cast h))
        (by have : (T.side i + T.side k : ℝ) < T.side j + T.side l := by exact_mod_cast h'
            linarith)).2
      simpa [Frame.adv, Frame.opp, add_assoc, ← add_smul, e] using this

/-- If triangles on both sides of a line have a corner at the same point, then six triangles meet
there or the point lies inside a side of another direction. -/
theorem six_or_half (h : T.Occ F) (h' : T.Occ F.opp) :
    T.Six F.v ∨ ∃ d j, T.Half F.v d j ∧ d ≠ F.d ∧ d ≠ F.d + 3 := by
  rcases occ_pattern h with H | ⟨τ, j, h₁, H⟩
  · exact .inl H
  · have h₂ := (H F rfl).1 h
    have h₃ := (H F.opp rfl).1 h'
    obtain ⟨v, d, c⟩ := F
    exact .inr ⟨τ, j, h₁, (by decide +kernel : ∀ τ d c, ¬InHalf τ (Frame.sector ⟨0, d, c⟩) →
      ¬InHalf τ (Frame.opp ⟨0, d, c⟩).sector → τ ≠ d ∧ τ ≠ d + 3) τ d c h₂ h₃⟩

/-- **Lemma 9.** If finitely many sides are shared, then apart from finitely many triangles all
sides lie in regular segments. -/
theorem regular_segments (fin : {F | T.Final F}.Finite) :
    {i | ∃ F, T.Flag i F ∧ ¬T.InRegular i F}.Finite := by
  set A₀ : Set ι := {i | ∃ F, T.Final F ∧ T.Flag i F}
  set A₁ : Set ι := {i | T.Marked i}
  set A₂ : Set ι := {i | ∃ F, T.Six F.v ∧ T.Flag i F}
  have f₀ : A₀.Finite := (fin.biUnion fun F _ => T.finite_flag F).subset
    fun i ⟨F, h, hi⟩ => Set.mem_biUnion h hi
  have f₂ : A₂.Finite := by
    refine ((finite_six fin).biUnion fun v _ => Set.finite_iUnion fun p : ZMod 6 × Bool =>
      T.finite_flag ⟨v, p.1, p.2⟩).subset fun i ⟨F, h, hi⟩ => ?_
    exact Set.mem_biUnion h (Set.mem_iUnion.2 ⟨(F.d, F.c), hi⟩)
  refine (f₀.union (finite_nbhd (T := T) (finite_nbhd (T := T)
    ((finite_marked fin).union f₂)))).subset ?_
  rintro i ⟨F, hi, hF⟩
  by_contra hA
  simp only [Set.mem_union, not_or] at hA
  obtain ⟨hA₀, hA⟩ := hA
  -- a pair `i`, `j` where `i` is shorter gives a regular segment
  have main : ∀ i j F, T.Flag i F → T.Flag j F.opp → T.side i < T.side j →
      i ∈ T.nbhd (T.nbhd (A₁ ∪ A₂)) ∧ j ∈ T.nbhd (T.nbhd (A₁ ∪ A₂)) ∨
        ∃ k, T.Regular j i k F.opp := by
    intro i j F hi hj hlt
    have hi' : T.Flag i F.opp.opp := by rwa [opp_opp]
    have mono : T.nbhd A₁ ⊆ T.nbhd (A₁ ∪ A₂) := by
      rintro l (hl | ⟨m, hm, h⟩)
      · exact .inl (.inl hl)
      · exact .inr ⟨m, .inl hm, h⟩
    rcases hi.next_ends hj hlt with ⟨k, hk, e⟩ | h | h
    · have e' : (T.side j : ℝ) = T.side i + T.side k := by exact_mod_cast e.symm
      by_cases h₂ : j ∈ A₂
      · have hj₂ : j ∈ T.nbhd (A₁ ∪ A₂) := subset_nbhd _ (.inr h₂)
        exact .inl ⟨mem_nbhd_opp hj₂ hj hi', subset_nbhd _ hj₂⟩
      refine .inr ⟨k, hj, hi', by rwa [opp_opp], e, ?_, ?_⟩
      · exact (six_or_half ⟨j, hj⟩ ⟨i, hi'⟩).resolve_left fun h => h₂ ⟨_, h, hj⟩
      · have hj' := hj.rev
        have h := six_or_half ⟨j, hj'⟩ ⟨k, by
          have := hk.rev
          rw [rev_eq] at this ⊢
          simpa [Frame.adv, Frame.opp, e', add_smul, add_assoc] using this⟩
        have h := h.resolve_left fun h => h₂ ⟨_, h, hj'⟩
        simp only [rev_eq] at h
        have e₃ : ∀ d : ZMod 6, d + 3 + 3 = d := by decide +kernel
        rw [e₃] at h
        obtain ⟨d, l, h₁, h₂, h₃⟩ := h
        exact ⟨d, l, h₁, h₃, h₂⟩
    · exact .inl ⟨subset_nbhd _ (mono h), mem_nbhd_opp (mono h) hi hj⟩
    · exact .inl ⟨mem_nbhd_opp (mono h) hj hi', subset_nbhd _ (mono h)⟩
  -- a side that does not continue at its start
  have half : ∀ F, T.Flag i F → T.Occ F.opp → T.InRegular i F := by
    rintro F hi ⟨j, hj⟩
    have hi' : T.Flag i F.opp.opp := by rwa [opp_opp]
    rcases lt_trichotomy (T.side i) (T.side j) with h | h | h
    · rcases main i j F hi hj h with h | ⟨k, hk⟩
      · exact absurd h.1 hA
      · exact ⟨j, i, k, _, hk, .inr (.inl ⟨rfl, .inl (opp_opp F).symm⟩)⟩
    · exact absurd ⟨F, ⟨i, j, hi, hj, h⟩, hi⟩ hA₀
    · rcases main j i F.opp hj hi' h with h | ⟨k, hk⟩
      · exact absurd h.2 hA
      · exact ⟨i, j, k, _, hk, .inl ⟨rfl, .inl (opp_opp F).symm⟩⟩
  by_cases h₁ : T.Occ F.opp
  · exact hF (half F hi h₁)
  by_cases h₂ : T.Occ (F.rev (T.side i)).opp
  · obtain ⟨L, R, R', G, hG, h⟩ := half _ hi.rev h₂
    have back : ∀ {G : Frame} {n : ℝ}, F.rev n = G ∨ F.rev n = G.rev n → F = G ∨ F = G.rev n := by
      rintro G n (h | h)
      · exact .inr (by rw [← h, rev_rev])
      · exact .inl (by rw [← rev_rev F n, h, rev_rev])
    refine hF ⟨L, R, R', G, hG, ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .inl ⟨rfl, back h⟩
    · exact .inr (.inl ⟨rfl, back h⟩)
    · exact .inr (.inr ⟨rfl, back h⟩)
  · exact hA (subset_nbhd _ (subset_nbhd _ (.inl (hi.marked_of_middle h₁ h₂))))

end Tiling
end Repeats
