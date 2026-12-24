module

public import SquareTilings.Prescribed
import Mathlib.Tactic

/-!
# Quarter-planes with a growth bound (Theorem 1, and the construction for Theorem 4)

Every board grows by the factor `P = 2^37` at each stage: the old board is one of
`P^2` equal squares, and the others are filled by `many_squares`. With
`t = 2^j`, stage `j` fills squares of side `M t^37`, cut into cells of side
`M t^25`, and uses every side up to `t^24`. `State`, `place` and `limit` are also
used for the other tilings of quarter-planes.
-/

@[expose] public section

namespace SquareTilings
open Finset

/-- Finitely many squares placed on `r` boards. -/
structure State (r : ℕ) where
  U : Finset ℕ
  k : ℕ → Fin r
  x : ℕ → ℕ
  y : ℕ → ℕ

/-- The squares in `s` lie in the boards `[0, V]^2` and cover each cell there once. -/
def Good {r : ℕ} (V : ℕ) (s : State r) : Prop :=
  (∀ n ∈ s.U, 1 ≤ n ∧ s.x n + n ≤ V ∧ s.y n + n ≤ V) ∧
  ∀ c u v, u < V → v < V → ∃! n, n ∈ s.U ∧ s.k n = c ∧ Covers (s.x n) (s.y n) n u v

/-- `s'` contains the squares of `s` at the same places. -/
def Extends {r : ℕ} (s s' : State r) : Prop :=
  s.U ⊆ s'.U ∧ ∀ n ∈ s.U, s'.k n = s.k n ∧ s'.x n = s.x n ∧ s'.y n = s.y n

/-- Extending twice is extending. -/
theorem Extends.trans {r : ℕ} {a b c : State r} (h : Extends a b) (h' : Extends b c) :
    Extends a c := by
  refine ⟨h.1.trans h'.1, fun n hn => ?_⟩
  have h1 := h.2 n hn
  have h2 := h'.2 n (h.1 hn)
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- The new squares of side `W` on the boards of side `P W`. The one in the
corner is left out when it is already tiled. -/
abbrev Blocks (r P V : ℕ) : Type :=
  Fin r × {p : Fin P × Fin P // V = 0 ∨ ¬ (p.1.val = 0 ∧ p.2.val = 0)}

/-- There are at most `r P^2` new squares. -/
theorem card_blocks (r P V : ℕ) : Fintype.card (Blocks r P V) ≤ r * P ^ 2 := by
  classical
  rw [Fintype.card_prod, Fintype.card_fin]
  refine Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans ?_)
  simp [sq]

/-- Place tiled squares of unused sides around the finished boards. -/
theorem place {r P W V : ℕ} (hr : 1 ≤ r) (hP : 1 ≤ P) (hW : 0 < W) (hV : V = 0 ∨ V = W)
    (s : State r) (hs : Good V s) (S : Blocks r P V → Finset ℕ)
    (hS : ∀ a, TilesRect W W (S a)) (hd : ∀ a b x, x ∈ S a → x ∈ S b → a = b)
    (hnew : ∀ a, ∀ x ∈ S a, x ∉ s.U) :
    ∃ s' : State r, Good (P * W) s' ∧ Extends s s' ∧ s'.U = s.U ∪ univ.biUnion S := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hVW : V ≤ P * W := by
    have : W ≤ P * W := Nat.le_mul_of_pos_left _ hP
    omega
  obtain ⟨k, x, y, hb, ht⟩ := glue (fun a : Blocks r P V => a.2.val.1.val * W)
    (fun a => a.2.val.2.val * W) (fun a => a.1) hS hd
  have hin (i : Fin P) : i.val * W + W ≤ P * W := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt
  have memU (n : ℕ) : n ∈ s.U ∪ univ.biUnion S ↔ n ∈ s.U ∨ ∃ a, n ∈ S a := by simp
  have hdiv (i u : ℕ) (h1 : i * W ≤ u) (h2 : u < i * W + W) : u / W = i :=
    Nat.div_eq_of_lt_le h1 (by rwa [Nat.succ_mul])
  let s' : State r :=
    { U := s.U ∪ univ.biUnion S
      k := fun n => if n ∈ s.U then s.k n else k n
      x := fun n => if n ∈ s.U then s.x n else x n
      y := fun n => if n ∈ s.U then s.y n else y n }
  refine ⟨s', ⟨?_, ?_⟩, ⟨subset_union_left, ?_⟩, rfl⟩
  · intro n hn
    by_cases hU : n ∈ s.U
    · have := hs.1 n hU
      simp only [s', hU, ite_true]
      omega
    · obtain ⟨a, ha⟩ := ((memU n).1 hn).resolve_left hU
      have h1 := hb a n ha
      have h2 := hin a.2.val.1
      have h3 := hin a.2.val.2
      simp only [s', hU, ite_false]
      omega
  · intro c u v hu hv
    by_cases hold : u < V ∧ v < V
    · obtain ⟨n, ⟨hn, hk, hc⟩, hun⟩ := hs.2 c u v hold.1 hold.2
      refine ⟨n, ⟨(memU n).2 (Or.inl hn), by simpa [s', hn] using hk,
        by simpa [s', hn] using hc⟩, ?_⟩
      rintro n' ⟨hn', hk', hc'⟩
      by_cases hU : n' ∈ s.U
      · exact hun n' ⟨hU, by simpa [s', hU] using hk', by simpa [s', hU] using hc'⟩
      · exfalso
        obtain ⟨a, ha⟩ := ((memU n').1 hn').resolve_left hU
        have h1 := hb a n' ha
        simp only [s', hU, ite_false] at hc'
        unfold Covers at hc'
        have hVW' : V = W := by omega
        have h2 := hdiv _ u (h1.2.2.1.trans hc'.1) (by omega)
        have h3 := hdiv _ v (h1.2.2.2.2.1.trans hc'.2.2.1) (by omega)
        rw [Nat.div_eq_of_lt (by omega)] at h2 h3
        rcases a.2.property with h | h
        · omega
        · exact h ⟨h2.symm, h3.symm⟩
    · have hiu : u / W < P := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hiv : v / W < P := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have eu := Nat.div_add_mod' u W
      have ev := Nat.div_add_mod' v W
      have mu := Nat.mod_lt u hW
      have mv := Nat.mod_lt v hW
      let a : Blocks r P V := ⟨c, ⟨(⟨u / W, hiu⟩, ⟨v / W, hiv⟩), by
        rcases hV with h | h
        · exact Or.inl h
        · refine Or.inr fun ⟨h1, h2⟩ => hold ?_
          dsimp only at h1 h2
          rw [h1, Nat.zero_mul] at eu
          rw [h2, Nat.zero_mul] at ev
          omega⟩⟩
      obtain ⟨n, ⟨hn, hc⟩, hun⟩ := ht a u v (by show u / W * W ≤ u; omega)
        (by show u < u / W * W + W; omega) (by show v / W * W ≤ v; omega)
        (by show v < v / W * W + W; omega)
      have hnU := hnew a n hn
      refine ⟨n, ⟨(memU n).2 (Or.inr ⟨a, hn⟩), ?_, by simpa [s', hnU] using hc⟩, ?_⟩
      · simpa [s', hnU] using (hb a n hn).2.1
      · rintro n' ⟨hn', hk', hc'⟩
        by_cases hU : n' ∈ s.U
        · exfalso
          have := hs.1 n' hU
          simp only [s', hU, ite_true] at hc'
          unfold Covers at hc'
          omega
        · obtain ⟨b, hb'⟩ := ((memU n').1 hn').resolve_left hU
          have h1 := hb b n' hb'
          simp only [s', hU, ite_false] at hc' hk'
          have hc'' := hc'
          unfold Covers at hc''
          have h2 := hdiv _ u (h1.2.2.1.trans hc''.1) (by omega)
          have h3 := hdiv _ v (h1.2.2.2.2.1.trans hc''.2.2.1) (by omega)
          have hba : b = a := by
            refine Prod.ext (h1.2.1.symm.trans hk') (Subtype.ext (Prod.ext ?_ ?_))
            · exact Fin.ext h2.symm
            · exact Fin.ext h3.symm
          exact hun n' ⟨hba ▸ hb', hc'⟩
  · intro n hn
    simp [s', hn]

/-- Build a sequence from a step that preserves an invariant. -/
theorem exists_seq {σ : Type} (I : ℕ → σ → Prop) (R : σ → σ → Prop) (s₀ : σ) (h₀ : I 0 s₀)
    (step : ∀ j s, I j s → ∃ s', I (j + 1) s' ∧ R s s') :
    ∃ f : ℕ → σ, ∀ j, I j (f j) ∧ R (f j) (f (j + 1)) := by
  classical
  have : Nonempty σ := ⟨s₀⟩
  choose! g hg using step
  let f : ℕ → σ := fun j => Nat.rec s₀ (fun j s => g j s) j
  have hf : ∀ j, I j (f j) := by
    intro j
    induction j with
    | zero => exact h₀
    | succ j ih => exact (hg j _ ih).1
  exact ⟨f, fun j => ⟨hf j, (hg j _ (hf j)).2⟩⟩

/-- The limit of growing boards covers whole quarter-planes. -/
theorem limit {r : ℕ} (V : ℕ → ℕ) (hV : ∀ j, j ≤ V j) (f : ℕ → State r)
    (hf : ∀ j, Good (V j) (f j)) (he : ∀ j, Extends (f j) (f (j + 1)))
    (hall : ∀ n, 1 ≤ n → ∃ j, n ∈ (f j).U) :
    ∃ (k : ℕ → Fin r) (x y : ℕ → ℕ),
      (∀ c u v, ∃! n, 1 ≤ n ∧ k n = c ∧ Covers (x n) (y n) n u v) ∧
      ∀ j, ∀ n ∈ (f j).U, k n = (f j).k n ∧ x n = (f j).x n ∧ y n = (f j).y n := by
  classical
  have mono : ∀ i j, i ≤ j → Extends (f i) (f j) := by
    intro i j hij
    induction hij with
    | refl => exact ⟨Subset.refl _, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    | step _ ih => exact ih.trans (he _)
  let J (n : ℕ) : ℕ := if h : ∃ j, n ∈ (f j).U then h.choose else 0
  have hJ (n : ℕ) (h : ∃ j, n ∈ (f j).U) : n ∈ (f (J n)).U := by
    simp only [J, h, dite_true]; exact h.choose_spec
  have same : ∀ j, ∀ n ∈ (f j).U, (f (J n)).k n = (f j).k n ∧ (f (J n)).x n = (f j).x n ∧
      (f (J n)).y n = (f j).y n := by
    intro j n hn
    have h1 := hJ n ⟨j, hn⟩
    have h2 := (mono _ _ (le_max_left j (J n))).2 n hn
    have h3 := (mono _ _ (le_max_right j (J n))).2 n h1
    exact ⟨h3.1.symm.trans h2.1, h3.2.1.symm.trans h2.2.1, h3.2.2.symm.trans h2.2.2⟩
  refine ⟨fun n => (f (J n)).k n, fun n => (f (J n)).x n, fun n => (f (J n)).y n, ?_,
    same⟩
  intro c u v
  have big (j : ℕ) (hj : u + v + 1 ≤ j) : u < V j ∧ v < V j := by
    have := hV j; omega
  obtain ⟨n, ⟨hn, hk, hc⟩, -⟩ := (hf (u + v + 1)).2 c u v (big _ le_rfl).1 (big _ le_rfl).2
  refine ⟨n, ⟨((hf _).1 n hn).1, ?_, ?_⟩, ?_⟩
  · exact (same _ n hn).1.trans hk
  · dsimp only
    rw [(same _ n hn).2.1, (same _ n hn).2.2]
    exact hc
  · rintro n' ⟨hn', hk', hc'⟩
    obtain ⟨i, hi⟩ := hall n' hn'
    let j := max i (u + v + 1)
    have h1 : n' ∈ (f j).U := (mono _ _ (le_max_left _ _)).1 hi
    have h2 : n ∈ (f j).U := (mono _ _ (le_max_right _ _)).1 hn
    have huniq := (hf j).2 c u v (big j (le_max_right _ _)).1 (big j (le_max_right _ _)).2
    refine huniq.unique ⟨h1, (same j n' h1).1.symm.trans hk', ?_⟩ ⟨h2, ?_, ?_⟩
    · dsimp only at hc'
      rwa [(same j n' h1).2.1, (same j n' h1).2.2] at hc'
    · have e := (mono _ _ (le_max_right i (u + v + 1))).2 n hn
      exact e.1.trans hk
    · have e := (mono _ _ (le_max_right i (u + v + 1))).2 n hn
      show Covers ((f j).x n) ((f j).y n) n u v
      rw [e.2.1, e.2.2]
      exact hc

/-- Side of the finished boards before stage `j`. -/
def board (M j : ℕ) : ℕ := if j = 0 then 0 else M * (2 ^ j) ^ 37

/-- The construction with its stages. `U j` is the set of sides used before stage `j`. -/
theorem quarter_stages (r : ℕ) (hr : 1 ≤ r) :
    ∃ (k : ℕ → Fin r) (x y : ℕ → ℕ) (M : ℕ) (U : ℕ → Finset ℕ), 1 ≤ M ∧
      (∀ c u v, ∃! n, 1 ≤ n ∧ k n = c ∧ Covers (x n) (y n) n u v) ∧
      U 0 = ∅ ∧ (∀ j, U j ⊆ U (j + 1)) ∧
      (∀ j, ∀ n ∈ U j, 1 ≤ n ∧ n ≤ M * (2 ^ j) ^ 25 ∧
        x n + n ≤ board M j ∧ y n + n ≤ board M j) ∧
      (∀ j n, 1 ≤ n → n ≤ (2 ^ j) ^ 24 → n ∈ U (j + 1)) ∧
      ∀ j c u v, u < board M j → v < board M j →
        ∃ n ∈ U j, k n = c ∧ Covers (x n) (y n) n u v := by
  classical
  obtain ⟨N₀, H⟩ := many_squares
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ 37 := ⟨_, rfl⟩
  have hP2 : 2 ≤ P := by rw [hP]; norm_num
  obtain ⟨K, hK⟩ : ∃ K, K = r * P ^ 2 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ Nat.mul_pos hr (Nat.pow_pos (by omega))
  let M : ℕ := N₀ + (130 * K) ^ 2
  have hM1 : (130 * K) ^ 2 ≤ M := Nat.le_add_left _ _
  have hMK : 130 * K ≤ (130 * K) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hM0 : N₀ ≤ M := Nat.le_add_right _ _
  have hMpos : 1 ≤ M := by omega
  let e (t : ℕ) : ℝ := ((M * t ^ 25 : ℕ) : ℝ) ^ ((1 : ℝ) / 100)
  let V (j : ℕ) : ℕ := board M j
  have hV1 (j : ℕ) : V (j + 1) = P * (M * (2 ^ j) ^ 37) := by
    simp only [V, board, Nat.succ_ne_zero, ite_false, hP]
    ring
  have hV0 (j : ℕ) : V j = 0 ∨ V j = M * (2 ^ j) ^ 37 := by
    simp only [V, board]; split <;> simp
  let I (j : ℕ) (s : State r) : Prop := Good (V j) s ∧
    (s.U.card : ℝ) ≤ 65 * K * ((2 ^ j : ℕ) : ℝ) ^ 24 * e (2 ^ j) ∧
    (∀ i, i < j → ∀ n, 1 ≤ n → n ≤ (2 ^ i) ^ 24 → n ∈ s.U) ∧
    ∀ n ∈ s.U, n ≤ M * (2 ^ j) ^ 25
  have step : ∀ j s, I j s → ∃ s', I (j + 1) s' ∧ Extends s s' := by
    rintro j s ⟨hs, hcard, hall, hside⟩
    obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ j := ⟨_, rfl⟩
    have ht1 : 1 ≤ t := by rw [ht]; exact Nat.one_le_two_pow
    rw [← ht] at hcard hside
    have hV := hV0 j
    rw [← ht] at hV
    have hNpos : 1 ≤ M * t ^ 25 := Nat.mul_pos hMpos (by positivity)
    have hbud : (130 * K * t ^ 24) ^ 25 ≤ (M * t ^ 25) ^ 24 := by
      calc
        (130 * K * t ^ 24) ^ 25 = (130 * K) ^ 25 * t ^ (24 * 25) := by rw [mul_pow, ← pow_mul]
        _ ≤ (130 * K) ^ (2 * 24) * t ^ (24 * 25) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ M ^ 24 * t ^ (24 * 25) := by
          rw [pow_mul (130 * K)]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM1 _)
        _ = _ := by rw [mul_pow, ← pow_mul]
    have hdiv : M * t ^ 25 = M * t ^ 37 / t ^ 12 := by
      symm
      apply Nat.div_eq_of_eq_mul_left (by positivity)
      ring
    have hbig : 130 * t ^ 24 ≤ M * t ^ 25 := by
      calc
        130 * t ^ 24 ≤ M * t ^ 24 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht1 (by norm_num))
    have hq : t ^ 12 ≤ t ^ 24 := Nat.pow_le_pow_right ht1 (by norm_num)
    have hq2 : (t ^ 12) ^ 2 = t ^ 24 := by rw [← pow_mul]
    let F := (Icc 1 (t ^ 24)).filter (· ∉ s.U)
    have hFc : F.card ≤ (t ^ 12) ^ 2 := by
      rw [hq2]
      simpa using card_filter_le (Icc 1 (t ^ 24)) (· ∉ s.U)
    have : Nonempty (Blocks r P (V j)) :=
      ⟨⟨⟨0, hr⟩, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Or.inr (by simp)⟩⟩⟩
    have hκ : (Fintype.card (Blocks r P (V j)) : ℝ) ≤ K := by
      rw [hK]; exact_mod_cast card_blocks r P (V j)
    have he0 : 0 ≤ e t := by positivity
    have hcount : 65 * (Fintype.card (Blocks r P (V j)) : ℝ) * ((t ^ 12 : ℕ) : ℝ) ^ 2 * e t ≤
        65 * K * (t : ℝ) ^ 24 * e t := by
      have : ((t ^ 12 : ℕ) : ℝ) ^ 2 = (t : ℝ) ^ 24 := by push_cast; ring
      rw [this]
      gcongr
    obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := H (t ^ 12) (M * t ^ 37) (M * t ^ 25) hdiv
      (Nat.one_le_pow _ _ ht1)
      (hM0.trans (Nat.le_mul_of_pos_right _ (by positivity))) (by omega)
      (κ := Blocks r P (V j)) F s.U hFc
      (fun a ha => by
        have := mem_Icc.mp (mem_filter.mp ha).1
        omega) (by
      refine le_trans ?_ (budget hNpos hbud)
      change _ + _ * e t ≤ _ * e t
      push_cast
      push_cast at hcount
      linarith)
    change _ ≤ _ * e t at h5
    obtain ⟨s', g1, g2, g3⟩ := place (P := P) (W := M * t ^ 37) hr (by omega)
      (by positivity) hV s hs S h1 h6 (fun a a' ha => by
        rcases h3 a a' ha with h | h
        · exact (mem_filter.mp h).2
        · exact h.1)
    refine ⟨s', ⟨?_, ?_, ?_, ?_⟩, g2⟩
    · rw [hV1, ← ht]; exact g1
    · have c1 : s'.U.card ≤ s.U.card + ∑ a, (S a).card := by
        rw [g3]
        exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      have c2 : (s'.U.card : ℝ) ≤ s.U.card + ∑ a, ((S a).card : ℝ) := by exact_mod_cast c1
      have c3 : e t ≤ e (2 * t) := by
        apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by norm_num)
        exact_mod_cast Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega : t ≤ 2 * t) 25)
      have c4 : 2 * (65 * (K : ℝ) * (t : ℝ) ^ 24 * e t) ≤
          65 * K * ((2 * t : ℕ) : ℝ) ^ 24 * e (2 * t) := by
        have h0 : 0 ≤ 65 * (K : ℝ) * (t : ℝ) ^ 24 := by positivity
        have : ((2 * t : ℕ) : ℝ) ^ 24 = 2 ^ 24 * (t : ℝ) ^ 24 := by push_cast; ring
        rw [this]
        calc
          _ = 2 * (65 * (K : ℝ) * (t : ℝ) ^ 24) * e t := by ring
          _ ≤ 2 ^ 24 * (65 * (K : ℝ) * (t : ℝ) ^ 24) * e (2 * t) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) h0) c3 he0 (by positivity)
          _ = _ := by ring
      have c5 : 2 ^ (j + 1) = 2 * t := by rw [ht, pow_succ, Nat.mul_comm]
      rw [c5]
      linarith
    · intro i hi n hn hni
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact g2.1 (hall i h n hn hni)
      · rw [← ht] at hni
        rw [g3]
        by_cases hnU : n ∈ s.U
        · exact mem_union_left _ hnU
        · obtain ⟨a, ha⟩ := h2 n (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, hni⟩, hnU⟩)
          exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, ha⟩)
    · intro n hn
      have c5 : 2 ^ (j + 1) = 2 * t := by rw [ht, pow_succ, Nat.mul_comm]
      have c6 : M * t ^ 25 ≤ M * (2 * t) ^ 25 :=
        Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega : t ≤ 2 * t) 25)
      rw [c5]
      refine le_trans ?_ c6
      rw [g3] at hn
      rcases mem_union.mp hn with h | h
      · exact hside n h
      · obtain ⟨a, -, ha⟩ := mem_biUnion.mp h
        rcases h3 a n ha with h | h
        · have := mem_Icc.mp (mem_filter.mp h).1
          omega
        · omega
  let s₀ : State r := ⟨∅, fun _ => ⟨0, hr⟩, fun _ => 0, fun _ => 0⟩
  have h₀ : I 0 s₀ := by
    refine ⟨⟨by simp [s₀], fun c u v hu => absurd hu (by simp [V, board])⟩,
      ?_, by simp, by simp [s₀]⟩
    simp only [s₀, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨f, hf⟩ := exists_seq I Extends s₀ h₀ step
  have reach : ∀ n, n ≤ (2 ^ n) ^ 24 := fun n =>
    (Nat.lt_two_pow_self).le.trans (Nat.le_self_pow (by norm_num) _)
  have hVj : ∀ j, j ≤ V j := by
    intro j
    rcases Nat.eq_zero_or_pos j with h | h
    · simp [h]
    · simp only [V, board, h.ne', ite_false]
      calc
        j ≤ 2 ^ j := Nat.lt_two_pow_self.le
        _ ≤ (2 ^ j) ^ 37 := Nat.le_self_pow (by norm_num) _
        _ ≤ _ := Nat.le_mul_of_pos_left _ hMpos
  obtain ⟨k, x, y, hcov, hpos⟩ := limit V hVj f (fun j => (hf j).1.1) (fun j => (hf j).2)
    (fun n hn => ⟨n + 1, (hf (n + 1)).1.2.2.1 n (by omega) n hn (reach n)⟩)
  have hzero : (f 0).U = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro n hn
    have h1 := (hf 0).1.1.1 n hn
    simp only [V, board, ite_true] at h1
    omega
  refine ⟨k, x, y, M, fun j => (f j).U, hMpos, hcov, hzero, fun j => (hf j).2.1, ?_, ?_, ?_⟩
  · intro j n hn
    obtain ⟨-, e1, e2⟩ := hpos j n hn
    have h1 := (hf j).1.1.1 n hn
    rw [e1, e2]
    exact ⟨h1.1, (hf j).1.2.2.2 n hn, h1.2⟩
  · intro j n hn hnj
    exact (hf (j + 1)).1.2.2.1 j (by omega) n hn hnj
  · intro j c u v hu hv
    obtain ⟨n, ⟨hn, hk, hc⟩, -⟩ := (hf j).1.1.2 c u v hu hv
    obtain ⟨e0, e1, e2⟩ := hpos j n hn
    exact ⟨n, hn, e0.trans hk, by rw [e1, e2]; exact hc⟩

/-- From `t^24 ≤ a^24 n` to `t^e ≤ a^e n^(e/24)`. -/
theorem root_bound {t n a : ℕ} (h : t ^ 24 ≤ a ^ 24 * n) (e : ℕ) :
    (t : ℝ) ^ e ≤ a ^ e * (n : ℝ) ^ ((e : ℝ) / 24) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hroot : (t : ℝ) ≤ a * (n : ℝ) ^ ((1 : ℝ) / 24) := by
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity)
      (by norm_num : 24 ≠ 0)).1 ?_
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 24)), ← Real.rpow_mul hn0,
      show (1 : ℝ) / 24 * ((24 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    exact_mod_cast h
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hroot e).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 24)), ← Real.rpow_mul hn0]
  congr 2
  ring

/-- The first stage that uses all sides up to `n`. -/
theorem stage_of (n : ℕ) (hn : 1 ≤ n) : ∃ j, n ≤ (2 ^ j) ^ 24 ∧ (2 ^ j) ^ 24 ≤ 2 ^ 24 * n := by
  have hex : ∃ j, n ≤ (2 ^ j) ^ 24 :=
    ⟨n, (Nat.lt_two_pow_self).le.trans (Nat.le_self_pow (by norm_num) _)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]
    norm_num
    omega
  · have h1 := Nat.find_min hex (Nat.sub_one_lt h.ne')
    have h2 : 2 ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h]
    rw [h2, mul_pow]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Boards that contain `1, …, n` have side `O(n^(37/24))`. -/
theorem board_growth {M n j : ℕ} (h : (2 ^ j) ^ 24 ≤ 2 ^ 24 * n) :
    (board M (j + 1) : ℝ) ≤ (M * 2 ^ 74 : ℝ) * (n : ℝ) ^ ((37 : ℝ) / 24) := by
  have h1 := root_bound h 37
  push_cast at h1
  have h2 : (board M (j + 1) : ℝ) = M * 2 ^ 37 * ((2 : ℝ) ^ j) ^ 37 := by
    simp only [board, Nat.succ_ne_zero, ite_false]
    push_cast
    ring
  rw [h2]
  calc
    _ ≤ (M * 2 ^ 37 : ℝ) * (2 ^ 37 * (n : ℝ) ^ ((37 : ℝ) / 24)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- **Theorem 1 with growth.** One square of each side `1, 2, 3, …` can be shared
out so that `r` quarter-planes are tiled, with the squares `1, …, n` within
`O(n^(37/24))` of the corners. -/
theorem quarter_planes (r : ℕ) (hr : 1 ≤ r) : ∃ (k : ℕ → Fin r) (x y : ℕ → ℕ),
    (∀ c u v, ∃! n, 1 ≤ n ∧ k n = c ∧ Covers (x n) (y n) n u v) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n i : ℕ, 1 ≤ i → i ≤ n →
      ((x i + i : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ((37 : ℝ) / 24) ∧
      ((y i + i : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ((37 : ℝ) / 24) := by
  obtain ⟨k, x, y, M, U, hM, hcov, -, -, hb, hall, -⟩ := quarter_stages r hr
  refine ⟨k, x, y, hcov, M * 2 ^ 74, by positivity, ?_⟩
  intro n i hi hin
  obtain ⟨j, h1, h2⟩ := stage_of n (hi.trans hin)
  have h3 := hb (j + 1) i (hall j i hi (hin.trans h1))
  have h4 := board_growth (M := M) h2
  exact ⟨le_trans (by exact_mod_cast h3.2.2.1) h4, le_trans (by exact_mod_cast h3.2.2.2) h4⟩

end SquareTilings
