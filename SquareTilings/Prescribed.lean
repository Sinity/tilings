module

public import SquareTilings.Tools
import Mathlib.Tactic

/-!
# Prescribed small tiles (Lemma 2, Theorem 3 and the corollary)

`many_squares` is Lemma 2. `prescribed` is Theorem 3, and `partition` divides the
positive integers into sets that each tile a square.
-/

@[expose] public section

namespace SquareTilings
open Finset

/-- With `q ≤ 2 √n` and `L ≥ 2 (D+1) n^(37/24)`, the cell side `L / q` is at least
`D n^(25/24)`. -/
theorem scale_facts {n L q D : ℕ} (hn : 1 ≤ n) (hq0 : 0 < q) (hq : q ^ 2 ≤ 4 * n)
    (hL : (2 * (D + 1) : ℝ) * (n : ℝ) ^ ((37 : ℝ) / 24) ≤ L) :
    D * n ≤ L / q ∧ D ^ 24 * n ^ 25 ≤ (L / q) ^ 24 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  set N := L / q with hN
  have hqr : (q : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg q) (by positivity)
      (by norm_num : 2 ≠ 0)).1 ?_
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hn0.le]
    norm_num
    exact_mod_cast hq
  have hlt : (L : ℝ) < q * (N + 1) := by
    have := Nat.lt_mul_div_succ L hq0
    exact_mod_cast this
  have hsplit : (n : ℝ) ^ ((37 : ℝ) / 24) =
      (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((25 : ℝ) / 24) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hroot : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  have he : (1 : ℝ) ≤ (n : ℝ) ^ ((25 : ℝ) / 24) := Real.one_le_rpow hn1 (by norm_num)
  have hen : (n : ℝ) ≤ (n : ℝ) ^ ((25 : ℝ) / 24) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) ≤ 25 / 24)
  have h1 : ((D : ℝ) + 1) * (n : ℝ) ^ ((25 : ℝ) / 24) < N + 1 := by
    have h2 : (q : ℝ) * (N + 1) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (N + 1) :=
      mul_le_mul_of_nonneg_right hqr (by positivity)
    rw [hsplit] at hL
    have h3 : (n : ℝ) ^ ((1 : ℝ) / 2) * (((D : ℝ) + 1) * (n : ℝ) ^ ((25 : ℝ) / 24)) <
        (n : ℝ) ^ ((1 : ℝ) / 2) * (N + 1) := by nlinarith
    exact lt_of_mul_lt_mul_left h3 hroot.le
  have h4 : (D : ℝ) * (n : ℝ) ^ ((25 : ℝ) / 24) ≤ N := by nlinarith
  constructor
  · have : (D : ℝ) * n ≤ N := (mul_le_mul_of_nonneg_left hen (Nat.cast_nonneg D)).trans h4
    exact_mod_cast this
  · have h5 := pow_le_pow_left₀ (by positivity) h4 24
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((25 : ℝ) / 24)), ← Real.rpow_mul hn0.le,
      show (25 : ℝ) / 24 * ((24 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h5
    exact_mod_cast h5

/-- **Lemma 2 (many squares).** Finitely many squares of side `L`, each cut into
`q^2` cells of side about `N = L / q`, are tiled simultaneously by squares of
different sides. Every element of `F` is used. All other sides avoid `X` and lie
between `N^(995/1000)` and `N/8`. -/
theorem many_squares : ∃ N₀ : ℕ, ∀ q L N : ℕ, N = L / q → 1 ≤ q → N₀ ≤ N → q ≤ N →
    ∀ {κ : Type} [Fintype κ] [Nonempty κ], ∀ F X : Finset ℕ,
    F.card ≤ q ^ 2 → (∀ x ∈ F, 1 ≤ x ∧ 4 * x ≤ N) →
    (X.card : ℝ) + 65 * Fintype.card κ * q ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 100)
      ≤ (N : ℝ) ^ ((97 : ℝ) / 100) →
    ∃ S : κ → Finset ℕ, (∀ a, TilesRect L L (S a)) ∧ (∀ x ∈ F, ∃ a, x ∈ S a) ∧
      (∀ a, ∀ x ∈ S a, x ∈ F ∨ (x ∉ X ∧ N ^ 995 ≤ x ^ 1000 ∧ 8 * x ≤ N)) ∧
      (∀ a, ∀ x ∈ S a, 1 ≤ x ∧ x < L) ∧
      (∑ a, ((S a).card : ℝ) ≤ 65 * Fintype.card κ * q ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 100)) ∧
      (∀ a b x, x ∈ S a → x ∈ S b → a = b) := by
  classical
  obtain ⟨N₀, H⟩ := stage
  refine ⟨max N₀ 1, ?_⟩
  intro q L N hN hq hN' hqN κ _ _ F X hFc hF hX
  obtain ⟨hN0, hNpos⟩ := max_le_iff.mp hN'
  have hdiv := Nat.div_add_mod L q
  have hmod := Nat.mod_lt L hq
  rw [← hN] at hdiv
  have hLN : L / N = q := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]; omega
  have hNL : N ≤ L := by
    have : N ≤ q * N := Nat.le_mul_of_pos_left _ hq
    omega
  obtain ⟨off, len, hlen, hcov, huniq⟩ := axis (V := L) hNpos
  let G := Fin (L / N) × Fin (L / N)
  let ι := κ × G
  have hcard : Fintype.card ι = Fintype.card κ * q ^ 2 := by
    simp only [ι, G, Fintype.card_prod, Fintype.card_fin, hLN, sq]
  have hcard1 : q ^ 2 ≤ Fintype.card ι := by
    rw [hcard]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨c, hc1, hc2, hc3⟩ := assign (ι := ι) F (by omega)
  have hcq (i : ι) : 4 * c i ≤ N := by
    rcases hc1 i with h | h
    · omega
    · exact (hF _ h).2
  have hroot := one_le_root hNpos
  have hcells : (Fintype.card ι : ℝ) * (1 + 64 * (N : ℝ) ^ ((1 : ℝ) / 100)) ≤
      65 * Fintype.card κ * q ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 100) := by
    have h2 : (Fintype.card ι : ℝ) = Fintype.card κ * q ^ 2 := by exact_mod_cast hcard
    rw [h2]
    calc
      _ ≤ (Fintype.card κ * q ^ 2 : ℝ) * (65 * (N : ℝ) ^ ((1 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  obtain ⟨S, hS, hSc, hSx, hSn, hSd⟩ := H N hN0 (fun i : ι => len i.2.1) (fun i => len i.2.2) c X
    (fun i => ⟨(hlen i.2.1).1, (hlen i.2.1).2.1, (hlen i.2.2).1, (hlen i.2.2).2.1⟩)
    hcq hc3 (by linarith)
  let T (a : κ) := univ.biUnion fun g : G => S (a, g)
  have memT (a : κ) (x : ℕ) : x ∈ T a ↔ ∃ g, x ∈ S (a, g) := by simp [T]
  have htile (a : κ) : TilesRect L L (T a) :=
    grid_tiles hNL hlen hcov huniq (S := fun g => S (a, g)) (fun g => hS (a, g))
      (fun g g' x h h' => congrArg Prod.snd (hSd _ _ x h h'))
  have pos (a : κ) (x : ℕ) (hx : x ∈ T a) : 1 ≤ x := by
    obtain ⟨X, Y, h, -⟩ := htile a
    exact (h x hx).1
  refine ⟨T, htile, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hc2 x hx
    have := (hF x hx).1
    exact ⟨i.1, (memT _ _).2 ⟨i.2, hi ▸ hSc i (by omega)⟩⟩
  · intro a x hx
    have h0 := pos a x hx
    obtain ⟨g, hg⟩ := (memT a x).1 hx
    rcases hSx _ x hg with h | h
    · rcases hc1 (a, g) with h1 | h1
      · omega
      · exact Or.inl (h ▸ h1)
    · exact Or.inr ⟨h.1, h.2.2⟩
  · intro a x hx
    have h0 := pos a x hx
    refine ⟨h0, ?_⟩
    obtain ⟨g, hg⟩ := (memT a x).1 hx
    rcases hSx _ x hg with h | h
    · have := hcq (a, g); omega
    · have := h.2.2.2; omega
  · calc
      ∑ a, ((T a).card : ℝ) ≤ ∑ a, ∑ g : G, ((S (a, g)).card : ℝ) :=
        sum_le_sum fun a _ => by exact_mod_cast card_biUnion_le
      _ = ∑ i : ι, ((S i).card : ℝ) := (Fintype.sum_prod_type (fun i : ι => ((S i).card : ℝ))).symm
      _ ≤ ∑ _i : ι, (1 + 64 * (N : ℝ) ^ ((1 : ℝ) / 100)) := sum_le_sum fun i _ => hSn i
      _ = (Fintype.card ι : ℝ) * (1 + 64 * (N : ℝ) ^ ((1 : ℝ) / 100)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := hcells
  · intro a b x ha hb
    obtain ⟨g, hg⟩ := (memT a x).1 ha
    obtain ⟨g', hg'⟩ := (memT b x).1 hb
    exact congrArg Prod.fst (hSd _ _ x hg hg')

/-- A square tiled by smaller squares has at least two tiles. -/
theorem one_lt_card_of_tiles {L : ℕ} {S : Finset ℕ} (hL : 0 < L) (h : TilesRect L L S)
    (hs : ∀ x ∈ S, x < L) : 1 < S.card := by
  obtain ⟨x, y, -, ht⟩ := h
  obtain ⟨a, ⟨ha, hac⟩, -⟩ := ht 0 0 hL hL
  obtain ⟨b, ⟨hb, hbc⟩, -⟩ := ht (L - 1) (L - 1) (by omega) (by omega)
  refine one_lt_card.2 ⟨a, ha, b, hb, ?_⟩
  rintro rfl
  have := hs a ha
  unfold Covers at hac hbc
  omega

/-- Theorem 3 for `k` squares at once, avoiding a further set of at most `n` sides. -/
theorem prescribed_many (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ F ⊆ Icc 1 n, ∀ X : Finset ℕ, X.card ≤ n → ∀ L : ℕ,
    C * (n : ℝ) ^ ((37 : ℝ) / 24) ≤ L →
    ∃ S : Fin k → Finset ℕ, (∀ a, TilesRect L L (S a) ∧ 1 < (S a).card) ∧
      (∀ x ∈ F, ∃ a, x ∈ S a) ∧ (∀ a, ∀ x ∈ S a, x ∈ F ∨ (x ∉ X ∧ n < x)) ∧
      (∀ a b x, x ∈ S a → x ∈ S b → a = b) := by
  obtain ⟨N₀, H⟩ := many_squares
  let D : ℕ := N₀ + (520 * k) ^ 2
  refine ⟨2 * (D + 1), by positivity, ?_⟩
  intro n hn F hF X hX L hL
  let q := Nat.sqrt n + 1
  have hq1 : n < q ^ 2 := by
    have := Nat.lt_succ_sqrt n
    simpa [q, sq] using this
  have hq2 : q ^ 2 ≤ 4 * n := by
    have h1 := Nat.sqrt_le n
    have h2 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
    show (Nat.sqrt n + 1) ^ 2 ≤ 4 * n
    nlinarith
  have hq0 : 0 < q := Nat.succ_pos _
  obtain ⟨hNn, hNp⟩ := scale_facts (D := D) hn hq0 hq2 hL
  have hk2 : 0 < (520 * k) ^ 2 := by positivity
  have hDn : D ≤ D * n := Nat.le_mul_of_pos_right _ hn
  have hD : N₀ + (520 * k) ^ 2 = D := rfl
  have hNpos : 1 ≤ L / q := by omega
  have hbud : (130 * k * q ^ 2) ^ 25 ≤ (L / q) ^ 24 := by
    refine le_trans ?_ hNp
    calc
      (130 * k * q ^ 2) ^ 25 ≤ (130 * k * (4 * n)) ^ 25 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hq2) _
      _ = (520 * k) ^ 25 * n ^ 25 := by rw [← mul_pow]; ring_nf
      _ ≤ (520 * k) ^ (2 * 24) * n ^ 25 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ ≤ D ^ 24 * n ^ 25 := by
        rw [pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have hbig : 130 * k * q ^ 2 ≤ L / q := by
    refine (Nat.pow_le_pow_iff_left (by norm_num : 25 ≠ 0)).1 (hbud.trans ?_)
    exact Nat.pow_le_pow_right hNpos (by norm_num)
  have hkq : 130 * q ^ 2 ≤ 130 * k * q ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hqq : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  have hFc : F.card ≤ n := by simpa using card_le_card hF
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨S, h1, h2, h3, h4, -, h6⟩ := H q L (L / q) rfl hq0 (by omega) (by omega)
    (κ := Fin k) F X (by omega)
    (fun x hx => by have := mem_Icc.mp (hF hx); omega) (by
      refine le_trans ?_ (budget hNpos hbud)
      have e1 := one_le_root hNpos
      have e2 : (X.card : ℝ) ≤ q ^ 2 := by exact_mod_cast hX.trans hq1.le
      have e3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have e4 : (0 : ℝ) ≤ (q : ℝ) ^ 2 := by positivity
      have e5 : (X.card : ℝ) ≤ 65 * k * q ^ 2 * ((L / q : ℕ) : ℝ) ^ ((1 : ℝ) / 100) := by
        calc
          (X.card : ℝ) ≤ 1 * q ^ 2 * 1 := by linarith
          _ ≤ 65 * k * q ^ 2 * ((L / q : ℕ) : ℝ) ^ ((1 : ℝ) / 100) := by
            apply mul_le_mul _ e1 zero_le_one (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) e4
      rw [Fintype.card_fin]
      push_cast

      linarith)
  have hL0 : 0 < L := by
    have := Nat.div_le_self L q
    omega
  refine ⟨S, fun a => ⟨h1 a, one_lt_card_of_tiles hL0 (h1 a) fun x hx => (h4 a x hx).2⟩, h2, ?_, h6⟩
  intro a x hx
  rcases h3 a x hx with h | h
  · exact Or.inl h
  · have := new_side_large hNpos hbud h.2.1
    exact Or.inr ⟨h.1, by omega⟩

/-- **Theorem 3.** -/
theorem prescribed : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ F ⊆ Icc 1 n, ∀ L : ℕ,
    C * (n : ℝ) ^ ((37 : ℝ) / 24) ≤ L →
    ∃ S : Finset ℕ, TilesRect L L S ∧ 1 < S.card ∧ S.filter (· ≤ n) = F := by
  obtain ⟨C, hC, H⟩ := prescribed_many 1 le_rfl
  refine ⟨C, hC, fun n hn F hF L hL => ?_⟩
  obtain ⟨S, h1, h2, h3, -⟩ := H n hn F hF ∅ (by simp) L hL
  refine ⟨S 0, (h1 0).1, (h1 0).2, ?_⟩
  ext a
  simp only [mem_filter]
  constructor
  · rintro ⟨ha, han⟩
    rcases h3 0 a ha with h | h
    · exact h
    · omega
  · intro ha
    obtain ⟨i, hi⟩ := h2 a ha
    rw [Subsingleton.elim i 0] at hi
    exact ⟨hi, (mem_Icc.mp (hF ha)).2⟩

/-- One step of the partition: a square tiled by unused sides, among them the
least unused one, with side in `A` and larger than `l`. -/
theorem partition_step {A : Set ℕ} (hA : A.Infinite) (U : Finset ℕ) (l : ℕ) :
    ∃ (S : Finset ℕ) (L : ℕ), L ∈ A ∧ l < L ∧ TilesRect L L S ∧ 1 < S.card ∧ Disjoint U S ∧
      ∀ j, 1 ≤ j → j ∉ U → (∀ i, 1 ≤ i → i < j → i ∈ U) → j ∈ S := by
  classical
  obtain ⟨C, -, H⟩ := prescribed
  have hex : ∃ i, 1 ≤ i ∧ i ∉ U := by
    refine ⟨U.sup id + 1, by omega, fun h => ?_⟩
    have := le_sup (f := id) h
    simp only [id] at this
    omega
  obtain ⟨hi1, hi2⟩ := Nat.find_spec hex
  have hmin : ∀ j, 1 ≤ j → j ∉ U → Nat.find hex ≤ j := fun j h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  generalize Nat.find hex = i at hi1 hi2 hmin
  let n := max i (U.sup id)
  obtain ⟨L, hLA, hL⟩ := hA.exists_gt (max l ⌈C * (n : ℝ) ^ ((37 : ℝ) / 24)⌉₊)
  obtain ⟨S, hS, hSc, hSF⟩ := H n (le_max_of_le_left hi1) {i}
    (by simp [n, hi1]) L ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL.le))
  refine ⟨S, L, hLA, lt_of_le_of_lt (le_max_left _ _) hL, hS, hSc, ?_, ?_⟩
  · rw [disjoint_left]
    intro a haU haS
    have h1 : a ≤ n := le_max_of_le_right (le_sup (f := id) haU)
    have h2 : a ∈ S.filter (· ≤ n) := mem_filter.mpr ⟨haS, h1⟩
    rw [hSF, mem_singleton] at h2
    exact hi2 (h2 ▸ haU)
  · intro j h1 h2 h3
    have h4 : i = j := by
      refine le_antisymm (hmin j h1 h2) ?_
      by_contra h
      exact hi2 (h3 i hi1 (by omega))
    have h5 : i ∈ S.filter (· ≤ n) := by rw [hSF]; exact mem_singleton_self i
    exact h4 ▸ (mem_filter.mp h5).1

/-- **Corollary.** The positive integers split into finite sets, each with more
than one element and each tiling a square, with outer sides in any infinite set. -/
theorem partition (A : Set ℕ) (hA : A.Infinite) :
    ∃ (P : ℕ → Finset ℕ) (L : ℕ → ℕ), StrictMono L ∧
      (∀ i, L i ∈ A ∧ TilesRect (L i) (L i) (P i) ∧ 1 < (P i).card) ∧
      ∀ n, 1 ≤ n → ∃! i, n ∈ P i := by
  classical
  choose S L h1 h2 h3 h4 h5 h6 using partition_step hA
  let g : ℕ → Finset ℕ × ℕ := fun k =>
    Nat.rec (∅, 0) (fun _ s => (s.1 ∪ S s.1 s.2, L s.1 s.2)) k
  have g1 (k : ℕ) : g (k + 1) = ((g k).1 ∪ S (g k).1 (g k).2, L (g k).1 (g k).2) := rfl
  have mono : ∀ i j, i ≤ j → (g i).1 ⊆ (g j).1 := by
    intro i j hij
    induction hij with
    | refl => exact Subset.refl _
    | step _ ih => exact ih.trans (by rw [g1]; exact subset_union_left)
  have full : ∀ k n, 1 ≤ n → n ≤ k → n ∈ (g k).1 := by
    intro k
    induction k with
    | zero => intro n h h'; omega
    | succ k ih =>
      intro n h h'
      rw [g1]
      by_cases hn : n ∈ (g k).1
      · exact mem_union_left _ hn
      · refine mem_union_right _ (h6 _ _ n h hn fun i hi hin => ih i hi (by omega))
  have only : ∀ i j n, i < j → n ∈ S (g i).1 (g i).2 → n ∉ S (g j).1 (g j).2 := by
    intro i j n hij hi hj
    have : n ∈ (g j).1 := mono (i + 1) j hij (by rw [g1]; exact mem_union_right _ hi)
    exact disjoint_left.mp (h5 _ _) this hj
  have some : ∀ k n, n ∈ (g k).1 → ∃ i, n ∈ S (g i).1 (g i).2 := by
    intro k
    induction k with
    | zero => intro n hn; exact absurd hn (notMem_empty n)
    | succ k ih =>
      intro n hn
      rw [g1] at hn
      rcases mem_union.mp hn with h | h
      · exact ih n h
      · exact ⟨k, h⟩
  refine ⟨fun k => S (g k).1 (g k).2, fun k => L (g k).1 (g k).2, ?_,
    fun i => ⟨h1 _ _, h3 _ _, h4 _ _⟩, ?_⟩
  · refine strictMono_nat_of_lt_succ fun k => ?_
    exact h2 (g (k + 1)).1 (g (k + 1)).2
  · intro n hn
    obtain ⟨i, hi⟩ := some n n (full n n hn le_rfl)
    refine ⟨i, hi, fun j hj => ?_⟩
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hj (only i j n h hi)
    · exact h.symm
    · exact absurd hi (only j i n h hj)

end SquareTilings
