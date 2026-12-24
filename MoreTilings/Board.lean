module

public import MoreTilings.Block
public import MoreTilings.Shelf
import Mathlib.Tactic

/-!
# The squares `1, …, n` in one square

`exists_board` is Theorem E without estimates: under a list of inequalities between the
parameters, a square of side `L` is tiled by different squares, among them `1, …, n`.

* `T`: the sides from `T` on are used in `J` blocks of `k²` consecutive squares.
* `N`: the scale of all other pieces. The blocks and the sides that are left are put into squares
  whose sides are multiples of `N`, and these are packed in shelves.
-/

@[expose] public section

namespace MoreTilings
open Finset SquareTilings

/-- Packed squares with sides `a i * N` are completed to a partition of the square of side `L` by
rectangles with sides at least `N`. -/
theorem exists_complement {ι : Type} (a px py : ι → ℕ) {m N L : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hL : (m + 1) * N ≤ L) (hin : ∀ i, px i + a i ≤ m ∧ py i + a i ≤ m)
    (hap : ∀ i j, i ≠ j → Apart a px py i j) :
    ∃ (φ : Type) (_ : Fintype φ) (R : ι ⊕ φ → Rect), IsPartition L L R ∧
      (∀ i, R (.inl i) = ⟨px i * N, py i * N, a i * N, a i * N⟩) ∧
      ∀ q, N ≤ (R (.inr q)).w ∧ N ≤ (R (.inr q)).h := by
  classical
  -- the item `i` covers the cell `(s, t)` of the grid
  let Cov (i : ι) (s t : ℕ) : Prop := (px i ≤ s ∧ s < px i + a i) ∧ py i ≤ t ∧ t < py i + a i
  let Free : Type := {q : Fin m × Fin m // ∀ i, ¬Cov i q.1 q.2}
  have : Fintype Free := Fintype.ofFinite _
  let R : ι ⊕ Free ⊕ Bool → Rect := Sum.elim (fun i => ⟨px i * N, py i * N, a i * N, a i * N⟩)
    (Sum.elim (fun q => ⟨q.1.1 * N, q.1.2 * N, N, N⟩)
      fun b => bif b then ⟨m * N, 0, L - m * N, L⟩ else ⟨0, m * N, m * N, L - m * N⟩)
  have hN0 : 0 < N := hN
  have hmN : N ≤ m * N := Nat.le_mul_of_pos_left _ hm
  have hL' : m * N + N ≤ L := by rwa [Nat.add_mul, one_mul] at hL
  have cell (x b u : ℕ) : (x * N ≤ u ∧ u < x * N + b * N) ↔ (x ≤ u / N ∧ u / N < x + b) := by
    rw [← Nat.add_mul, Nat.le_div_iff_mul_le hN0, Nat.div_lt_iff_lt_mul hN0]
  have hitem (i : ι) (u v : ℕ) : (R (.inl i)).Contains u v ↔ Cov i (u / N) (v / N) :=
    and_congr (cell _ _ _) (cell _ _ _)
  have hfree (q : Free) (u v : ℕ) :
      (R (.inr (.inl q))).Contains u v ↔ u / N = q.1.1 ∧ v / N = q.1.2 := by
    have h1 := cell q.1.1 1 u
    have h2 := cell q.1.2 1 v
    rw [one_mul] at h1 h2
    refine (and_congr h1 h2).trans ?_
    omega
  have hlt (u : ℕ) : u / N < m ↔ u < m * N := Nat.div_lt_iff_lt_mul hN0
  refine ⟨Free ⊕ Bool, inferInstance, R, ⟨?_, ?_⟩, fun _ => rfl, ?_⟩
  · rintro (i | q | b)
    · have h1 : (px i + a i) * N ≤ m * N := Nat.mul_le_mul_right _ (hin i).1
      have h2 : (py i + a i) * N ≤ m * N := Nat.mul_le_mul_right _ (hin i).2
      rw [Nat.add_mul] at h1 h2
      simp only [R, Sum.elim_inl]
      omega
    · have h1 : (q.1.1 + 1) * N ≤ m * N := Nat.mul_le_mul_right _ q.1.1.isLt
      have h2 : (q.1.2 + 1) * N ≤ m * N := Nat.mul_le_mul_right _ q.1.2.isLt
      rw [Nat.add_mul, one_mul] at h1 h2
      simp only [R, Sum.elim_inl, Sum.elim_inr]
      omega
    · cases b <;> simp only [R, Sum.elim_inr, Bool.cond_true, Bool.cond_false] <;> omega
  · intro u v hu hv
    -- the two strips
    have htrue : (R (.inr (.inr true))).Contains u v ↔ m * N ≤ u := by
      simp only [R, Sum.elim_inr, Bool.cond_true, Rect.Contains]; omega
    have hfalse : (R (.inr (.inr false))).Contains u v ↔ u < m * N ∧ m * N ≤ v := by
      simp only [R, Sum.elim_inr, Bool.cond_false, Rect.Contains]; omega
    have item_lt (i : ι) (h : (R (.inl i)).Contains u v) : u < m * N ∧ v < m * N := by
      have h1 := (hitem i u v).1 h
      have h2 := hin i
      rw [← hlt, ← hlt]
      omega
    have free_lt (q : Free) (h : (R (.inr (.inl q))).Contains u v) :
        u < m * N ∧ v < m * N := by
      obtain ⟨h1, h2⟩ := (hfree q u v).1 h
      rw [← hlt, ← hlt, h1, h2]
      exact ⟨q.1.1.isLt, q.1.2.isLt⟩
    by_cases h1 : m * N ≤ u
    · refine ⟨.inr (.inr true), htrue.2 h1, ?_⟩
      rintro (i | q | (_ | _)) h
      · have := item_lt i h; omega
      · have := free_lt q h; omega
      · have := hfalse.1 h; omega
      · rfl
    by_cases h2 : m * N ≤ v
    · refine ⟨.inr (.inr false), hfalse.2 ⟨by omega, h2⟩, ?_⟩
      rintro (i | q | (_ | _)) h
      · have := item_lt i h; omega
      · have := free_lt q h; omega
      · rfl
      · exact absurd (htrue.1 h) h1
    by_cases h3 : ∃ i, Cov i (u / N) (v / N)
    · obtain ⟨i, hi⟩ := h3
      refine ⟨.inl i, (hitem i u v).2 hi, ?_⟩
      rintro (j | q | (_ | _)) h
      · have hj := (hitem j u v).1 h
        by_contra hne
        have := hap j i fun e => hne (by rw [e])
        simp only [Apart, Cov] at this hi hj
        omega
      · obtain ⟨g1, g2⟩ := (hfree q u v).1 h
        exact absurd (g1 ▸ g2 ▸ hi) (q.2 i)
      · have := hfalse.1 h; omega
      · exact absurd (htrue.1 h) h1
    · rw [not_exists] at h3
      let q₀ : Free := ⟨(⟨u / N, (hlt u).2 (by omega)⟩, ⟨v / N, (hlt v).2 (by omega)⟩), h3⟩
      refine ⟨.inr (.inl q₀), (hfree q₀ u v).2 ⟨rfl, rfl⟩, ?_⟩
      rintro (j | q | (_ | _)) h
      · exact absurd ((hitem j u v).1 h) (h3 j)
      · obtain ⟨g1, g2⟩ := (hfree q u v).1 h
        congr 2
        exact Subtype.ext (Prod.ext (Fin.ext g1.symm) (Fin.ext g2.symm))
      · have := hfalse.1 h; omega
      · exact absurd (htrue.1 h) h1
  · rintro (q | (_ | _))
    · exact ⟨le_rfl, le_rfl⟩
    · simp only [R, Sum.elim_inr, Bool.cond_false]; omega
    · simp only [R, Sum.elim_inr, Bool.cond_true]; omega

/-- **Theorem E without estimates.** `s` bounds the sides of the packed squares in units of `N`,
`q` and `p` bound the number of cells at the scales `T` and `N`. The last inequality bounds the
number of squares with sides above `n`. -/
theorem exists_board : ∃ K₀ : ℕ, ∀ n T k J N s d q p L : ℕ, K₀ ≤ T → K₀ ≤ N → Odd k →
    k ^ 3 ≤ T → T + J * k ^ 2 ≤ n + 1 →
    32 * (k * n) + 256 * T ≤ q * T → (65 * (J * q)) ^ 25 ≤ T ^ 24 →
    (J = 0 ∨ N ≤ k * T) → 4 * n ≤ N → n ^ 1000 < N ^ 995 →
    L * L ≤ p * (N * N) → (65 * (p + (n - J * k ^ 2))) ^ 25 ≤ N ^ 24 →
    0 < d → 1 ≤ s → (k * n + 16 * T) / N + 2 ≤ s → (s + d + 1) * N ≤ L →
    ∑ j ∈ range J, ((k * (T + j * k ^ 2) + 16 * T) / N + 2) ^ 2 + (n - J * k ^ 2) ≤ d ^ 2 →
    ∃ S : Finset ℕ, Icc 1 n ⊆ S ∧ TilesRect L L S ∧ ((#(S \ Icc 1 n) : ℕ) : ℝ) ≤
      (65 * (p + (n - J * k ^ 2)) : ℕ) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
  classical
  obtain ⟨K₀, H⟩ := fill_long
  refine ⟨max K₀ 1, ?_⟩
  intro n T k J N s d q p L hT hN hk hkT hJ hq hbT hbig h4 hnN hp hbN hd hs hs' hL harea
  have hT1 : 1 ≤ T := le_of_max_le_right hT
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hk1 : 1 ≤ k := hk.pos
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk1
  let l (j : Fin J) : ℕ := T + j * k ^ 2
  have hl (j : Fin J) : l j + k ^ 2 ≤ T + J * k ^ 2 := by
    have : (j.val + 1) * k ^ 2 ≤ J * k ^ 2 := Nat.mul_le_mul_right _ j.isLt
    rw [Nat.add_mul, one_mul] at this
    simp only [l]
    omega
  have hTl (j : Fin J) : T ≤ l j := Nat.le_add_right _ _
  have hln (j : Fin J) : l j ≤ n := by have := hl j; omega
  -- the margins of the blocks, filled at scale `T`
  choose μ hμ w h hw hsum hblock using fun j => exists_block hk hkT (hTl j)
  obtain ⟨A, a1, -, a3, a4, -⟩ := H T (le_of_max_le_left hT) (ι := Σ j, μ j) (κ := Empty)
    (fun i => w i.1 i.2) (fun i => h i.1 i.2) (fun e => e.elim) (fun i => hw i.1 i.2)
    (fun e => e.elim) (fun e => e.elim) (by
      refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ?_) _) hbT
      rw [Fintype.card_empty, add_zero]
      refine sum_cells_le hT1 _ _ ?_
      rw [Fintype.sum_sigma]
      calc
        ∑ j, ∑ i, w j i * h j i ≤ ∑ _j : Fin J, q * (T * T) := sum_le_sum fun j _ => by
          refine (hsum j).trans ?_
          have h1 : k * l j ≤ k * n := Nat.mul_le_mul_left _ (hln j)
          calc
            32 * T * (k * l j) + 256 * T ^ 2 ≤ 32 * T * (k * n) + 256 * T ^ 2 := by
              have := Nat.mul_le_mul_left (32 * T) h1
              omega
            _ = (32 * (k * n) + 256 * T) * T := by ring
            _ ≤ q * T * T := Nat.mul_le_mul_right _ hq
            _ = q * (T * T) := by ring
        _ = J * q * (T * T) := by simp; ring)
  have asmall (i) (x : ℕ) (hx : x ∈ A (.inl i)) : 8 * x ≤ T := by
    rcases a3 _ x hx with ⟨e, -⟩ | g
    · exact e.elim
    · exact g.2
  let b (j : Fin J) : ℕ := k * l j + 16 * T
  let B (j : Fin J) : Finset ℕ :=
    Ico (l j) (l j + k ^ 2) ∪ univ.biUnion fun i => A (.inl ⟨j, i⟩)
  have hB (j : Fin J) : TilesRect (b j) (b j) (B j) := by
    refine hblock j _ (fun i => a1 ⟨j, i⟩) (fun i i' x hx hx' => ?_) fun i x hx => ?_
    · simpa using a4 _ _ x hx hx'
    · have := asmall _ x hx
      have := hTl j
      omega
  have hBn (j : Fin J) (x : ℕ) (hx : x ∈ B j) : x ≤ n := by
    rcases mem_union.1 hx with hx | hx
    · have := mem_Ico.1 hx
      have := hl j
      omega
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
      have := asmall _ x hi
      omega
  have hBd (j j' : Fin J) (x : ℕ) (hx : x ∈ B j) (hx' : x ∈ B j') : j = j' := by
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hx' with hx' | hx'
    · have h1 := mem_Ico.1 hx
      have h2 := mem_Ico.1 hx'
      by_contra hne
      rcases lt_or_gt_of_ne hne with g | g
      · have : (j.val + 1) * k ^ 2 ≤ j' * k ^ 2 := Nat.mul_le_mul_right _ g
        rw [Nat.add_mul, one_mul] at this
        simp only [l] at h1 h2
        omega
      · have : (j'.val + 1) * k ^ 2 ≤ j * k ^ 2 := Nat.mul_le_mul_right _ g
        rw [Nat.add_mul, one_mul] at this
        simp only [l] at h1 h2
        omega
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx'
      have := asmall _ x hi
      have := (mem_Ico.1 hx).1
      have := hTl j
      omega
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
      have := asmall _ x hi
      have := (mem_Ico.1 hx').1
      have := hTl j'
      omega
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
      obtain ⟨i', -, hi'⟩ := mem_biUnion.1 hx'
      have := congrArg (Sum.elim (fun p => some p.1) fun _ => none) (a4 _ _ x hi hi')
      simpa using this
  -- the sides up to `n` that are left
  let F : Finset ℕ := Icc 1 n \ univ.biUnion B
  have hF (x : ℕ) (hx : x ∈ F) : (1 ≤ x ∧ x ≤ n) ∧ ∀ j, x ∉ B j := by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    exact ⟨mem_Icc.1 h1, fun j hj => h2 (mem_biUnion.2 ⟨j, mem_univ j, hj⟩)⟩
  have hFcard : #F ≤ n - J * k ^ 2 := by
    have h1 : Ico T (T + J * k ^ 2) ⊆ univ.biUnion B := by
      intro x hx
      obtain ⟨g1, g2⟩ := mem_Ico.1 hx
      have g3 : (x - T) / k ^ 2 < J := (Nat.div_lt_iff_lt_mul hk2).2 (by omega)
      refine mem_biUnion.2 ⟨⟨_, g3⟩, mem_univ _, mem_union_left _ (mem_Ico.2 ?_)⟩
      have g4 := Nat.div_mul_le_self (x - T) (k ^ 2)
      have g5 := Nat.lt_div_mul_add (a := x - T) hk2
      simp only [l]
      omega
    have h2 : F ⊆ Icc 1 n \ Ico T (T + J * k ^ 2) := sdiff_subset_sdiff le_rfl h1
    have h3 : Ico T (T + J * k ^ 2) ⊆ Icc 1 n := by
      intro x hx
      have := mem_Ico.1 hx
      exact mem_Icc.2 (by omega)
    have h4 := card_le_card h2
    rw [card_sdiff_of_subset h3, Nat.card_Icc, Nat.card_Ico] at h4
    omega
  -- packing
  let a : Fin J ⊕ ↥F → ℕ := Sum.elim (fun j => b j / N + 2) fun _ => 1
  obtain ⟨px, py, hin, hap⟩ := exists_packing a (s := s) hd (by
    rintro (j | x)
    · refine le_trans ?_ hs'
      have : k * l j ≤ k * n := Nat.mul_le_mul_left _ (hln j)
      exact Nat.add_le_add_right (Nat.div_le_div_right (by simp only [b]; omega)) 2
    · exact hs) (by
    rw [Fintype.sum_sum_type]
    refine le_trans ?_ harea
    refine Nat.add_le_add (le_of_eq ?_) ?_
    · exact Fin.sum_univ_eq_sum_range
        (fun j => ((k * (T + j * k ^ 2) + 16 * T) / N + 2) ^ 2) J
    · simpa [a] using hFcard)
  obtain ⟨φ, hφ, R, hR, hRi, hRq⟩ := exists_complement a px py (by omega) hN1 hL hin hap
  -- the margins of the packed blocks
  let c (j : Fin J) : ℕ := (b j / N + 2) * N
  have hbc (j : Fin J) : b j + N ≤ c j := by
    have := Nat.lt_div_mul_add (a := b j) hN1
    simp only [c, Nat.add_mul]
    omega
  have hNb (j : Fin J) : N ≤ b j := by
    have h1 : N ≤ k * T := hbig.resolve_left (by have := j.isLt; omega)
    have h2 : k * T ≤ k * l j := Nat.mul_le_mul_left _ (hTl j)
    simp only [b]
    omega
  let Q (j : Fin J) : Fin 3 → Rect :=
    ![⟨0, 0, b j, b j⟩, ⟨b j, 0, c j - b j, c j⟩, ⟨0, b j, b j, c j - b j⟩]
  have hQ (j : Fin J) : IsPartition (c j) (c j) (Q j) :=
    corner_partition (by have := hbc j; omega)
  -- all remaining rectangles, filled at scale `N`
  let P : (Fin J × Bool) ⊕ φ → Rect :=
    Sum.elim (fun e => Q e.1 (bif e.2 then 1 else 2)) fun e => R (.inr e)
  have hcells : ∑ e, (P e).w / N * ((P e).h / N) + Fintype.card ↥F ≤ p + (n - J * k ^ 2) := by
    refine Nat.add_le_add (sum_cells_le hN1 _ _ (le_trans ?_ hp)) (by simpa using hFcard)
    have h1 := hR.area_le
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
    have h2 : ∑ e : Fin J × Bool, (P (.inl e)).w * (P (.inl e)).h ≤
        ∑ j, (R (.inl (.inl j))).w * (R (.inl (.inl j))).h := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun j _ => ?_
      have h3 := (hQ j).area_le
      rw [Fin.sum_univ_three] at h3
      rw [Fintype.sum_bool, hRi]
      exact le_trans (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _) h3
    rw [Fintype.sum_sum_type]
    have h3 : ∑ e : φ, (P (.inr e)).w * (P (.inr e)).h =
      ∑ e, (R (.inr e)).w * (R (.inr e)).h := rfl
    omega
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := H N (le_of_max_le_left hN) (fun e => (P e).w) (fun e => (P e).h)
    (Subtype.val : ↥F → ℕ) (by
      rintro (⟨j, _ | _⟩ | e)
      · have := hbc j
        have := hNb j
        change N ≤ b j ∧ N ≤ c j - b j
        omega
      · have := hbc j
        change N ≤ c j - b j ∧ N ≤ c j
        omega
      · exact hRq e) (by
      rintro ⟨x, hx⟩
      have := (hF x hx).1
      dsimp only
      omega) Subtype.val_injective (by
      exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hcells) _) hbN)
  -- the sets `B j` and `D e` are disjoint
  let G : Fin J ⊕ (((Fin J × Bool) ⊕ φ) ⊕ ↥F) → Finset ℕ := Sum.elim B D
  have hBD (j e x) (hx : x ∈ B j) (hx' : x ∈ D e) : False := by
    rcases d3 e x hx' with ⟨⟨y, hy⟩, rfl⟩ | ⟨g, -⟩
    · exact (hF x hy).2 j hx
    · exact absurd (g.trans (pow_le_pow_left₀ (Nat.zero_le _) (hBn j x hx) _)) hnN.not_ge
  have hG (e e' x) (hx : x ∈ G e) (hx' : x ∈ G e') : e = e' := by
    rcases e with j | e <;> rcases e' with j' | e'
    · rw [hBd j j' x hx hx']
    · exact (hBD j e' x hx hx').elim
    · exact (hBD j' e x hx' hx).elim
    · rw [d4 e e' x hx hx']
  -- the parts of each packed square, and the tiling of the whole
  let at' (j : Fin J) : Fin 3 → Fin J ⊕ (((Fin J × Bool) ⊕ φ) ⊕ ↥F) :=
    ![.inl j, .inr (.inl (.inl (j, true))), .inr (.inl (.inl (j, false)))]
  have hat (j j' : Fin J) (i i' : Fin 3) (h : at' j i = at' j' i') : j = j' ∧ i = i' := by
    fin_cases i <;> fin_cases i' <;> simp [at'] at h ⊢ <;> exact h
  let E (j : Fin J) : Finset ℕ := univ.biUnion fun i => G (at' j i)
  have hE (j : Fin J) : TilesRect (c j) (c j) (E j) := by
    refine (hQ j).glue (fun i => ?_) fun i i' x hx hx' => (hat j j i i' (hG _ _ x hx hx')).2
    fin_cases i
    · exact hB j
    · exact d1 (.inl (j, true))
    · exact d1 (.inl (j, false))
  let S : (Fin J ⊕ ↥F) ⊕ φ → Finset ℕ :=
    Sum.elim (Sum.elim E fun x => D (.inr x)) fun e => D (.inl (.inr e))
  refine ⟨univ.biUnion S, ?_, hR.glue ?_ ?_, ?_⟩
  · intro x hx
    by_cases hxF : x ∈ F
    · exact mem_biUnion.2 ⟨.inl (.inr ⟨x, hxF⟩), mem_univ _, (d2 ⟨x, hxF⟩).2⟩
    · obtain ⟨j, -, hj⟩ := mem_biUnion.1 (not_not.1 fun h => hxF (mem_sdiff.2 ⟨hx, h⟩))
      exact mem_biUnion.2 ⟨.inl (.inl j), mem_univ _, mem_biUnion.2 ⟨0, mem_univ _, hj⟩⟩
  · rintro ((j | x) | e)
    · rw [hRi]
      exact hE j
    · rw [hRi]
      change TilesRect (1 * N) (1 * N) (D (.inr x))
      rw [one_mul]
      exact (d2 x).1
    · exact d1 (.inr e)
  · -- every side in `S i` lies in a set `G e` that belongs to `i`
    let own : Fin J ⊕ (((Fin J × Bool) ⊕ φ) ⊕ ↥F) → (Fin J ⊕ ↥F) ⊕ φ :=
      Sum.elim (fun j => .inl (.inl j)) (Sum.elim (Sum.elim (fun e => .inl (.inl e.1)) .inr)
        fun x => .inl (.inr x))
    have hown (i x) (hx : x ∈ S i) : ∃ e, own e = i ∧ x ∈ G e := by
      rcases i with (j | y) | e
      · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
        refine ⟨at' j i, ?_, hi⟩
        fin_cases i <;> rfl
      · exact ⟨.inr (.inr y), rfl, hx⟩
      · exact ⟨.inr (.inl (.inr e)), rfl, hx⟩
    intro i i' x hx hx'
    obtain ⟨e, rfl, he⟩ := hown i x hx
    obtain ⟨e', rfl, he'⟩ := hown i' x hx'
    rw [hG e e' x he he']
  · -- a side above `n` belongs to some `D e`
    have hsub : univ.biUnion S \ Icc 1 n ⊆ univ.biUnion D := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 h1
      have hBx (j : Fin J) (hj : x ∈ B j) : x ∈ univ.biUnion D := by
        obtain ⟨X, Y, g, -⟩ := hB j
        exact absurd (mem_Icc.2 ⟨(g x hj).1, hBn j x hj⟩) h2
      rcases i with (j | y) | e
      · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hi
        fin_cases i
        · exact hBx j hi
        · exact mem_biUnion.2 ⟨_, mem_univ _, hi⟩
        · exact mem_biUnion.2 ⟨_, mem_univ _, hi⟩
      · exact mem_biUnion.2 ⟨_, mem_univ _, hi⟩
      · exact mem_biUnion.2 ⟨_, mem_univ _, hi⟩
    calc
      _ ≤ ((#(univ.biUnion D) : ℕ) : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ _ := d5
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.mul_le_mul_left 65 hcells

end MoreTilings
