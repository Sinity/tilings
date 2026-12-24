module

public import Repeats.Vertex
public import Mathlib.Logic.Relation

/-!
# The descent

A *token* is a side of a triangle with a direction, such that no side of the triangle continues at
the start and the triangle across is at least as large. From a token that is not final (the two
triangles are different in size) one passes to a next token. Different tokens have different next
tokens and every chain ends in a final token, a shared side. So if there are finitely many shared
sides, there are finitely many *sources*, tokens that are not next tokens
(`Tiling.finite_sources`). Lemma 9 finds a source near every irregular place of the tiling.
-/

@[expose] public section

namespace Repeats

/-! ### Frames at one point -/

/-- The sector of the triangle at its corner. -/
def Frame.sector (F : Frame) : ZMod 6 := if F.c then F.d else F.d - 1

theorem rev_eq (F : Frame) (n : ℝ) : F.rev n = ⟨F.v + n • u F.d, F.d + 3, !F.c⟩ := by
  have h : ∀ (d : ZMod 6) (c : Bool), d + 2 * sg c + sg c = d + 3 := by decide +kernel
  simp only [Frame.rev, Frame.turn, Frame.flip, h]

theorem rev_rev (F : Frame) (n : ℝ) : (F.rev n).rev n = F := by
  rw [Frame.rev, Frame.rev, turn_flip, flip_flip, turn_turn_turn]

namespace Tiling
variable {ι : Type*} {T : Tiling ι} {i j k : ι} {F G : Frame}

theorem occ_flip : T.Occ F.flip ↔ T.Occ F :=
  ⟨fun ⟨i, h⟩ => ⟨i, flip_flip F ▸ h.flip⟩, fun ⟨i, h⟩ => ⟨i, h.flip⟩⟩

theorem flag_sector : T.Flag i F ↔ T.Flag i ⟨F.v, F.sector, true⟩ := by
  obtain ⟨v, d, c⟩ := F
  cases c
  · have e : Frame.flip ⟨v, d, false⟩ = ⟨v, d - 1, true⟩ := by
      simp [Frame.flip, sg, sub_eq_add_neg]
    simp only [Frame.sector, Bool.false_eq_true, ite_false, ← e]
    exact ⟨Flag.flip, fun h => flip_flip (⟨v, d, false⟩ : Frame) ▸ h.flip⟩
  · simp [Frame.sector]

/-- At most one triangle has a given frame. -/
theorem Flag.unique (h : T.Flag i F) (h' : T.Flag j F) : i = j :=
  (germ_of_flag (flag_sector.1 h)).unique (germ_of_flag (flag_sector.1 h'))

/-- Around a corner all six sectors are taken by corners, or all except three in a row. -/
theorem occ_pattern (h : T.Occ F) : (∀ G : Frame, G.v = F.v → T.Occ G) ∨
    ∃ d j, T.Half F.v d j ∧ ∀ G : Frame, G.v = F.v → (T.Occ G ↔ ¬InHalf d G.sector) := by
  have e : ∀ G : Frame, T.Occ G ↔ T.Occ ⟨G.v, G.sector, true⟩ := fun G =>
    exists_congr fun _ => flag_sector
  rcases vertex ((e F).1 h) with h | ⟨d, j, h₁, h₂⟩
  · exact .inl fun G hG => (e G).2 (hG ▸ h _)
  · exact .inr ⟨d, j, h₁, fun G hG => (e G).trans (hG ▸ h₂ _)⟩

/-- At a corner at most one side of a triangle continues. -/
theorem Flag.occ_or (h : T.Flag i F) : T.Occ F.opp ∨ T.Occ F.flip.opp := by
  rcases occ_pattern ⟨i, h⟩ with H | ⟨τ, -, -, H⟩
  · exact .inl (H _ rfl)
  · have h₀ := (H F rfl).1 ⟨i, h⟩
    rw [H F.opp rfl, H F.flip.opp rfl]
    obtain ⟨v, d, c⟩ := F
    exact (by decide +kernel : ∀ τ d c, ¬InHalf τ (Frame.sector ⟨0, d, c⟩) →
      ¬InHalf τ (Frame.opp ⟨0, d, c⟩).sector ∨ ¬InHalf τ (Frame.flip ⟨0, d, c⟩).opp.sector) τ d c h₀

/-- The triangle beside a flank is the middle one. -/
theorem Flag.middle (h : T.Flag i F) (h₁ : T.Occ F.opp) (h₂ : ¬T.Occ F.flip.opp) :
    T.Occ F.opp.flip.opp := by
  rcases occ_pattern ⟨i, h⟩ with H | ⟨τ, -, -, H⟩
  · exact H _ rfl
  · have h₀ := (H F rfl).1 ⟨i, h⟩
    rw [H F.opp rfl] at h₁
    rw [H F.flip.opp rfl] at h₂
    rw [H F.opp.flip.opp rfl]
    obtain ⟨v, d, c⟩ := F
    exact (by decide +kernel : ∀ τ d c, ¬InHalf τ (Frame.sector ⟨0, d, c⟩) →
      ¬InHalf τ (Frame.opp ⟨0, d, c⟩).sector → ¬¬InHalf τ (Frame.flip ⟨0, d, c⟩).opp.sector →
      ¬InHalf τ (Frame.opp ⟨0, d, c⟩).flip.opp.sector) τ d c h₀ h₁ h₂

/-- If a side continues at its end, then behind the end comes another triangle on the same line, and
the line continues on the other side. -/
theorem Flag.next (h : T.Flag i F) (h₁ : ¬T.Occ (F.rev (T.side i)).opp) :
    T.Occ (F.adv (T.side i)) ∧ ¬T.Occ (F.adv (T.side i)).opp := by
  rw [rev_eq] at h₁
  have h₂ := h.rev
  rw [rev_eq] at h₂
  rcases occ_pattern ⟨i, h₂⟩ with H | ⟨τ, -, -, H⟩
  · exact absurd (H (Frame.opp _) rfl) h₁
  · have h₀ := (H _ rfl).1 ⟨i, h₂⟩
    rw [H (Frame.opp _) rfl] at h₁
    rw [H (F.adv _) rfl, H (F.adv _).opp rfl]
    obtain ⟨v, d, c⟩ := F
    exact (by decide +kernel : ∀ τ d c, ¬InHalf τ (Frame.sector ⟨0, d + 3, !c⟩) →
      ¬¬InHalf τ (Frame.opp ⟨0, d + 3, !c⟩).sector →
      ¬InHalf τ (Frame.sector ⟨0, d, c⟩) ∧ ¬¬InHalf τ (Frame.opp ⟨0, d, c⟩).sector) τ d c h₀ h₁

/-- A point inside a side of a triangle. -/
theorem Flag.half (h : T.Flag j G) {a : ℝ} (h₀ : 0 < a) (h₁ : a < T.side j) :
    T.Half (G.v + a • u G.d) (if G.c then G.d else G.d + 3) j := by
  have hb : Bary G (T.side j) (G.v + a • u G.d) a 0 (T.side j - a) := ⟨by ring, by simp⟩
  rcases hc : G.c with _ | _
  · have h₂ := h.rev
    have h₃ := hb.turn.flip
    rw [← Frame.rev, rev_eq, hc] at h₃
    rw [rev_eq, hc] at h₂
    exact ⟨_, _, _, sub_pos.2 h₁, h₀, h₂, h₃⟩
  · refine ⟨G.v, a, T.side j - a, h₀, sub_pos.2 h₁, ?_, ?_⟩
    · simpa [← hc] using h
    · simpa [← hc] using hb

/-- Inside a side of a triangle, on its own side of the line, there are no corners. -/
theorem Flag.inside (h : T.Flag j G) {a : ℝ} (h₀ : 0 < a) (h₁ : a < T.side j) :
    ¬T.Occ ⟨G.v + a • u G.d, G.d, G.c⟩ ∧ ¬T.Occ ⟨G.v + a • u G.d, G.d + 3, !G.c⟩ := by
  have H := h.half h₀ h₁
  have key : ∀ d c, InHalf (if c then d else d + 3) (Frame.sector ⟨0, d, c⟩) ∧
      InHalf (if c then d else d + 3) (Frame.sector ⟨0, d + 3, !c⟩) := by decide +kernel
  exact ⟨fun ⟨i, hi⟩ => H.not_occ (key G.d G.c).1 ⟨i, flag_sector.1 hi⟩,
    fun ⟨i, hi⟩ => H.not_occ (key G.d G.c).2 ⟨i, flag_sector.1 hi⟩⟩

/-- The shorter one of two triangles that start together ends inside a side of the longer one. -/
theorem Flag.short (h : T.Flag j F.opp) (hlt : T.side i < T.side j) :
    ¬T.Occ (F.rev (T.side i)).opp := by
  have hi : (0 : ℝ) < T.side i := by exact_mod_cast T.one_le i
  have := (h.inside hi (by exact_mod_cast hlt)).2
  rw [rev_eq]
  simpa [Frame.opp] using this

/-! ### Tokens -/

/-- No side continues at the start of `F`, and the triangle across is larger. -/
def Open (T : Tiling ι) (F : Frame) : Prop :=
  ∃ i j, T.Flag i F ∧ T.Flag j F.opp ∧ T.side i < T.side j ∧ T.Occ F.flip.opp

/-- Two triangles share the side described by `F`. -/
def Final (T : Tiling ι) (F : Frame) : Prop :=
  ∃ i j, T.Flag i F ∧ T.Flag j F.opp ∧ T.side i = T.side j

/-- A token, final or not. -/
def Token (T : Tiling ι) (F : Frame) : Prop :=
  T.Open F ∨ T.Final F

/-- The side `E` of the triangle `i` continues at neither end, and `i` is a flank at the start. The
descent crosses such sides. -/
def Cross (T : Tiling ι) (i : ι) (E : Frame) : Prop :=
  T.Flag i E ∧ ¬T.Occ E.flip.opp ∧ T.Occ (E.rev (T.side i)).opp

/-- `G` is the next token of `F`. The side that is crossed, `G.opp`, is the first or the second side
after `F` in the same triangle. -/
def Step (T : Tiling ι) (F G : Frame) : Prop :=
  T.Open F ∧ ∃ i, T.Cross i G.opp ∧
    (F = (G.opp.turn (T.side i)).turn (T.side i) ∨ F = G.opp.turn (T.side i))

/-- The triangle across a crossed side has a token there, and it is not larger. -/
theorem Cross.token (h : T.Cross i F) : ∃ j, T.Flag j F.opp ∧ T.Token F.opp ∧
    (T.Final F.opp ∨ T.side j < T.side i) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨j, hj⟩ := h₁.occ_or.resolve_right h₂
  have hi : T.Flag i F.opp.opp := by rwa [opp_opp]
  rcases lt_trichotomy (T.side i) (T.side j) with h | h | h
  · exact absurd h₃ (hj.short h)
  · exact ⟨j, hj, .inr ⟨j, i, hj, hi, h.symm⟩, .inl ⟨j, i, hj, hi, h.symm⟩⟩
  · exact ⟨j, hj, .inl ⟨j, i, hj, hi, h, h₁.middle ⟨j, hj⟩ h₂⟩, .inr h⟩

/-- **Lemma 8**, first part: every token that is not final has a next one. -/
theorem exists_step (hi : T.Flag i F) (h : T.Open F) :
    ∃ G j, T.Step F G ∧ T.Flag j G ∧ T.Token G ∧ (T.Final G ∨ T.side j < T.side i) := by
  have ⟨i', j, h₁, h₂, h₃, h₄⟩ := h
  obtain rfl := h₁.unique hi
  suffices ∃ E, T.Cross i' E ∧
      (F = (E.turn (T.side i')).turn (T.side i') ∨ F = E.turn (T.side i')) by
    obtain ⟨E, hE, e⟩ := this
    obtain ⟨k, hk, hk'⟩ := hE.token
    exact ⟨E.opp, k, ⟨h, i', by rwa [opp_opp], by rwa [opp_opp]⟩, hk, hk'⟩
  have h₅ := h₂.short h₃
  by_cases h₆ : T.Occ ((F.turn (T.side i')).rev (T.side i')).opp
  · exact ⟨_, ⟨hi.turn, h₅, h₆⟩, .inl (turn_turn_turn _ _).symm⟩
  · refine ⟨_, ⟨hi.turn.turn, h₆, ?_⟩, .inr (turn_turn_turn _ _).symm⟩
    rwa [Frame.rev, turn_turn_turn]

/-- **Lemma 8**, second part: different tokens have different next tokens. -/
theorem Step.injective {F' : Frame} (h : T.Step F G) (h' : T.Step F' G) : F = F' := by
  obtain ⟨hF, i, hi, e⟩ := h
  obtain ⟨hF', i', hi', e'⟩ := h'
  obtain rfl := hi.1.unique hi'.1
  -- the two rules exclude each other
  have key : T.Open ((G.opp.turn (T.side i)).turn (T.side i)) →
      ¬T.Open (G.opp.turn (T.side i)) := by
    rintro ⟨-, -, -, -, -, h₁⟩ ⟨k, l, h₂, h₃, h₄, -⟩
    obtain rfl := h₂.unique hi.1.turn
    exact h₃.short h₄ h₁
  rcases e with rfl | rfl <;> rcases e' with rfl | rfl
  · rfl
  · exact absurd hF' (key hF)
  · exact absurd hF (key hF')
  · rfl

/-- Every chain ends in a final token. -/
theorem Token.reaches (h : T.Token F) : ∃ G, T.Final G ∧ Relation.ReflTransGen T.Step F G := by
  have key : ∀ n, ∀ i F, T.Flag i F → T.side i ≤ n → T.Token F →
      ∃ G, T.Final G ∧ Relation.ReflTransGen T.Step F G := by
    intro n
    induction n with
    | zero => intro i F _ h; exact absurd (T.one_le i) (by omega)
    | succ n ih =>
      intro i F hi hn h
      rcases h with h | h
      · obtain ⟨G, j, h₁, h₂, h₃, h₄⟩ := exists_step hi h
        rcases h₄ with h₄ | h₄
        · exact ⟨G, h₄, .single h₁⟩
        · obtain ⟨K, h₅, h₆⟩ := ih j G h₂ (by omega) h₃
          exact ⟨K, h₅, .head h₁ h₆⟩
      · exact ⟨F, h, .refl⟩
  obtain ⟨i, hi⟩ : T.Occ F := h.elim (fun ⟨i, _, h, _⟩ => ⟨i, h⟩) fun ⟨i, _, h, _⟩ => ⟨i, h⟩
  exact key _ i F hi le_rfl h

/-- A token that is not a next token. -/
def Source (T : Tiling ι) (F : Frame) : Prop := T.Token F ∧ ∀ G, ¬T.Step G F

/-- There are at most as many sources as final tokens. -/
theorem finite_sources (fin : {F | T.Final F}.Finite) : {F | T.Source F}.Finite := by
  choose! g hg using fun F (h : T.Token F) => h.reaches
  refine Set.Finite.of_injOn (f := g) (fun F hF => (hg F hF.1).1) ?_ fin
  intro F hF F' hF' e
  have h := (hg F hF.1).2
  have h' := (hg F' hF'.1).2
  rw [← e] at h'
  have eq_of : ∀ {F F' : Frame}, T.Source F' → Relation.ReflTransGen T.Step F F' → F = F' := by
    intro F F' hF' h
    rcases h.cases_tail with h | ⟨K, -, h⟩
    · exact h.symm
    · exact absurd h (hF'.2 K)
  rcases Relation.ReflTransGen.total_of_right_unique (r := Function.swap T.Step)
    (fun _ _ _ h h' => h.injective h') (Relation.reflTransGen_swap.2 h)
    (Relation.reflTransGen_swap.2 h') with h | h
  · exact (eq_of hF (Relation.reflTransGen_swap.1 h)).symm
  · exact eq_of hF' (Relation.reflTransGen_swap.1 h)

/-! ### Sources near irregular places -/

/-- A crossed side gives a source if neither of the two possible old tokens exists. -/
theorem Cross.source (h : T.Cross i F) (h₁ : ¬T.Open ((F.turn (T.side i)).turn (T.side i)))
    (h₂ : ¬T.Open (F.turn (T.side i))) : T.Source F.opp := by
  obtain ⟨-, -, ht, -⟩ := h.token
  refine ⟨ht, ?_⟩
  rintro G ⟨hG, k, hk, e⟩
  rw [opp_opp] at hk e
  obtain rfl := hk.1.unique h.1
  rcases e with rfl | rfl
  · exact h₁ hG
  · exact h₂ hG

/-- A token whose crossed side continues at its end, or does not continue at its start, is a
source. -/
theorem Token.source (h : T.Token G) (hi : T.Flag i G.opp)
    (h' : T.Occ G.opp.flip.opp ∨ ¬T.Occ (G.opp.rev (T.side i)).opp) : T.Source G := by
  refine ⟨h, ?_⟩
  rintro F ⟨-, k, ⟨hk, h₁, h₂⟩, -⟩
  obtain rfl := hk.unique hi
  exact h'.elim h₁ (· h₂)

/-- The triangles across from a source. -/
def Marked (T : Tiling ι) (i : ι) : Prop := ∃ G, T.Source G ∧ T.Flag i G.opp

/-- A side that continues at both ends. -/
theorem Flag.marked_of_middle (h : T.Flag i F) (h₁ : ¬T.Occ F.opp)
    (h₂ : ¬T.Occ (F.rev (T.side i)).opp) : T.Marked i := by
  have key : ∀ F, T.Flag i F → ¬T.Occ F.opp → ¬T.Occ (F.rev (T.side i)).opp →
      T.Occ ((F.turn (T.side i)).turn (T.side i)).opp → T.Marked i := by
    intro F h h₁ h₂ h₃
    refine ⟨F.flip.opp, Cross.source (i := i) ⟨h.flip, by rwa [flip_flip], ?_⟩ ?_ ?_,
      by rw [opp_opp]; exact h.flip⟩
    · rwa [Frame.rev, turn_flip, flip_flip]
    · rintro ⟨-, l, -, hl, -⟩
      rw [turn_flip, turn_flip, turn_turn_turn] at hl
      exact h₂ ⟨l, hl⟩
    · rw [turn_flip]
      rintro ⟨k, l, hk, hl, hlt, -⟩
      obtain rfl := hk.unique h.turn.turn.flip
      have h₄ := hl.short hlt
      rw [Frame.rev, turn_flip, flip_flip, turn_turn_turn] at h₄
      exact h.turn.occ_or.elim h₄ h₂
  rcases h.turn.turn.occ_or with h₃ | h₃
  · exact key F h h₁ h₂ h₃
  · refine key _ h.rev h₂ (by rwa [rev_rev]) ?_
    rwa [Frame.rev, turn_flip, turn_flip, turn_turn_turn]

/-- The end of a segment with two triangles on each side: the longer triangle `i` and the shorter
one start together, and the side of `i` continues at its other end. -/
theorem Flag.marked_of_two (h : T.Flag i F) (h₁ : T.Flag j F.opp) (hlt : T.side j < T.side i)
    (h₂ : ¬T.Occ (F.rev (T.side i)).opp) : T.Marked i := by
  have not_open : ¬T.Open F := by
    rintro ⟨k, l, hk, hl, hkl, -⟩
    obtain rfl := hk.unique h
    obtain rfl := hl.unique h₁
    omega
  by_cases h₃ : T.Occ F.opp.flip.opp
  · have hi : T.Flag i F.opp.opp := by rwa [opp_opp]
    exact ⟨F.opp, Token.source (.inl ⟨j, i, h₁, hi, hlt, h₃⟩) hi (.inr (by rwa [opp_opp])), hi⟩
  · have h₄ : T.Occ F.flip.opp := by
      by_contra h₄
      exact h₃ (h.middle ⟨j, h₁⟩ h₄)
    by_cases h₅ : T.Occ ((F.turn (T.side i)).turn (T.side i)).flip.opp
    · refine ⟨_, Cross.source (i := i) (F := F.turn (T.side i)) ⟨h.turn, h₂, h₅⟩ ?_ ?_,
        by rw [opp_opp]; exact h.turn⟩
      · rwa [turn_turn_turn]
      · rintro ⟨k, l, hk, hl, hkl, -⟩
        obtain rfl := hk.unique h.turn.turn
        have := hl.short hkl
        rw [Frame.rev, turn_turn_turn] at this
        exact this h₄
    · refine ⟨_, Cross.source (i := i) (F := (F.turn (T.side i)).turn (T.side i))
        ⟨h.turn.turn, h₅, ?_⟩ ?_ ?_, by rw [opp_opp]; exact h.turn.turn⟩
      · rwa [Frame.rev, turn_turn_turn]
      · rw [turn_turn_turn]
        rintro ⟨-, -, -, -, -, h⟩
        exact h₂ h
      · rwa [turn_turn_turn]

/-- A point where six triangles meet is the start of a source. -/
theorem source_of_six {v : ℝ × ℝ} (h : ∀ F : Frame, F.v = v → T.Occ F) :
    ∃ F, T.Source F ∧ F.v = v := by
  have key : ∀ F : Frame, F.v = v → ∀ i j, T.Flag i F → T.Flag j F.opp → T.side i ≤ T.side j →
      T.Source F := fun F hF i j hi hj hij => by
    refine Token.source ?_ hj (.inl (h _ hF))
    rcases hij.lt_or_eq with hij | hij
    · exact .inl ⟨i, j, hi, hj, hij, h _ hF⟩
    · exact .inr ⟨i, j, hi, hj, hij⟩
  obtain ⟨i, hi⟩ := h ⟨v, 0, true⟩ rfl
  obtain ⟨j, hj⟩ := h (Frame.opp ⟨v, 0, true⟩) rfl
  rcases le_total (T.side i) (T.side j) with hij | hij
  · exact ⟨_, key _ rfl i j hi hj hij, rfl⟩
  · exact ⟨_, key _ rfl j i hj (by rwa [opp_opp]) hij, rfl⟩

end Tiling
end Repeats
