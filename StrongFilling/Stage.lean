module

public import StrongFilling.Main
public import SquareTilings.Prescribed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Prescribed small tiles with a logarithmic loss (Theorem 3)

`stage_log` and `many_squares_log` are `SquareTilings.stage` and `SquareTilings.many_squares`, with
`strong_filling` in place of the filling lemma. `prescribed_log` is Theorem 3 for outer sides
`L ≥ C n^(3/2) (log 2n)^21`.
-/

@[expose] public section

namespace StrongFilling

open Finset Real Filter SquareTilings

/-- The widths of the four rectangles around a centred square of side `c` in a cell of width `w`. -/
def gapWidth (w c : ℕ) : Fin 4 → ℕ :=
  ![(w - c) / 2 + c, w - c - (w - c) / 2, c + (w - c - (w - c) / 2), (w - c) / 2]

/-- Their heights in a cell of height `h`. -/
def gapHeight (h c : ℕ) : Fin 4 → ℕ :=
  ![(h - c) / 2, (h - c) / 2 + c, h - c - (h - c) / 2, c + (h - c - (h - c) / 2)]

theorem gap_sides {N w h c : ℕ} (hN : 4 ≤ N) (hw : N ≤ w ∧ w ≤ 2 * N ∧ N ≤ h ∧ h ≤ 2 * N)
    (hc : 4 * c ≤ N) (j : Fin 4) : N ≤ 4 * gapWidth w c j ∧ gapWidth w c j ≤ 4 * N ∧
      N ≤ 4 * gapHeight h c j ∧ gapHeight h c j ≤ 4 * N := by
  fin_cases j <;> simp [gapWidth, gapHeight] <;> omega

/-- A `w × h` cell with a centred square of side `c` and four tiled rectangles around it. -/
theorem fill_around {w h c : ℕ} (hcw : c ≤ w) (hch : c ≤ h) {T : Fin 4 → Finset ℕ}
    {S : Finset ℕ} (hT : ∀ j, TilesRect (gapWidth w c j) (gapHeight h c j) (T j))
    (hd : ∀ i j x, x ∈ T i → x ∈ T j → i = j) (hc : ∀ j, c ∉ T j)
    (hS : ∀ x, x ∈ S ↔ (x = c ∧ c ≠ 0) ∨ ∃ j, x ∈ T j) : TilesRect w h S := by
  classical
  let u := (w - c) / 2
  let v := (h - c) / 2
  let px : Option (Fin 4) → ℕ := fun o => o.elim u ![0, u + c, u, 0]
  let py : Option (Fin 4) → ℕ := fun o => o.elim v ![0, 0, v + c, v]
  let lw : Option (Fin 4) → ℕ := fun o => o.elim c fun j => gapWidth w c j
  let lh : Option (Fin 4) → ℕ := fun o => o.elim c fun j => gapHeight h c j
  let R : Option (Fin 4) → Finset ℕ := fun o => o.elim (if c = 0 then ∅ else {c}) T
  have hu : u = (w - c) / 2 := rfl
  have hv : v = (h - c) / 2 := rfl
  have centre (x : ℕ) : x ∈ R none ↔ x = c ∧ c ≠ 0 := by
    by_cases h0 : c = 0 <;> simp [R, h0]
  have e : S = univ.biUnion R := by
    ext x
    rw [hS, mem_biUnion]
    simp only [mem_univ, true_and, Option.exists, centre]
    rfl
  rw [e]
  refine tile_regions (px := px) (py := py) (w := lw) (h := lh) ?_ ?_ ?_ ?_ ?_
  · rintro (_ | j)
    · simp only [px, py, lw, lh, Option.elim]
      omega
    · fin_cases j <;> simp [px, py, lw, lh, gapWidth, gapHeight] <;> omega
  · intro a b ha hb
    simp only [Option.exists, Fin.exists_fin_succ]
    simp [px, py, lw, lh, gapWidth, gapHeight]
    omega
  · rintro a b (_ | i) (_ | j) h1 h2
    · rfl
    · exfalso
      fin_cases j <;> simp [px, py, lw, lh, gapWidth, gapHeight] at h1 h2 <;> omega
    · exfalso
      fin_cases i <;> simp [px, py, lw, lh, gapWidth, gapHeight] at h1 h2 <;> omega
    · fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso; simp [px, py, lw, lh, gapWidth, gapHeight] at h1 h2; omega)
  · rintro (_ | j)
    · by_cases h0 : c = 0
      · refine ⟨fun _ => 0, fun _ => 0, fun n hn => ?_, fun a b ha => ?_⟩
        · exact absurd h0 ((centre n).mp hn).2
        · simp only [lw, Option.elim] at ha
          omega
      · refine ⟨fun _ => 0, fun _ => 0, fun n hn => ?_, fun a b ha hb => ⟨c, ?_, ?_⟩⟩
        · obtain ⟨rfl, -⟩ := (centre n).mp hn
          simp only [lw, lh, Option.elim]
          omega
        · simp only [lw, lh, Option.elim] at ha hb
          refine ⟨(centre c).mpr ⟨rfl, h0⟩, ?_⟩
          unfold Covers
          dsimp only
          omega
        · exact fun n hn => ((centre n).mp hn.1).1
    · exact hT j
  · rintro (_ | i) (_ | j) x h1 h2
    · rfl
    · exact absurd (((centre x).mp h1).1 ▸ h2) (hc j)
    · exact absurd (((centre x).mp h2).1 ▸ h1) (hc i)
    · exact congrArg some (hd i j x h1 h2)

/-- Cells with sides in `[N, 2N]` are tiled simultaneously. Cell `i` contains a square of side `c i`
if `c i ≠ 0`. All other squares are new. -/
theorem stage_log : ∃ (N₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ N ≥ N₀, 1 ≤ log (N : ℝ) ∧
    ∀ {ι : Type} [Fintype ι] (w h c : ι → ℕ) (X : Finset ℕ),
    (∀ i, N ≤ w i ∧ w i ≤ 2 * N ∧ N ≤ h i ∧ h i ≤ 2 * N) →
    (∀ i, 4 * c i ≤ N) → (∀ i j, c i = c j → c i ≠ 0 → i = j) →
    #X + C * Fintype.card ι * log N ^ 8 ≤ N / (C * log N ^ 13) →
    ∃ S : ι → Finset ℕ, (∀ i, TilesRect (w i) (h i) (S i)) ∧
      (∀ i, c i ≠ 0 → c i ∈ S i) ∧
      (∀ i, ∀ x ∈ S i, x = c i ∨
        (x ∉ X ∧ (∀ j, x ≠ c j) ∧ N / (C * log N ^ 4) ≤ x ∧ 2 * x ≤ N)) ∧
      (∀ i, (#(S i) : ℝ) ≤ C * log N ^ 8) ∧
      (∀ i j x, x ∈ S i → x ∈ S j → i = j) := by
  classical
  obtain ⟨N₀, B, hB, H⟩ := strong_filling
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 1)
  refine ⟨max N₀ (max N₁ 4), 4 * B + 1, by linarith, fun N hN => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨hN0, hN1, hN4⟩ := hN
  have hL := hN₁ N hN1
  refine ⟨hL, ?_⟩
  intro ι _ w h c X hw hc hinj hX
  have hL8 : 1 ≤ log (N : ℝ) ^ 8 := one_le_pow₀ hL
  have hL0 : 0 < log (N : ℝ) := by linarith
  have weaken (k : ℕ) : (N : ℝ) / ((4 * B + 1) * log N ^ k) ≤ N / (B * log N ^ k) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨T, hT, hTx, hTc, hTd⟩ := H N hN0 (fun q : ι × Fin 4 => gapWidth (w q.1) (c q.1) q.2)
    (fun q => gapHeight (h q.1) (c q.1) q.2) (X ∪ univ.image c)
    (fun q => gap_sides hN4 (hw q.1) (hc q.1) q.2) <| by
      refine le_trans ?_ (hX.trans (weaken 13))
      have h1 : (#(X ∪ univ.image c) : ℝ) ≤ #X + Fintype.card ι := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
      have h2 : (Fintype.card (ι × Fin 4) : ℝ) = Fintype.card ι * 4 := by simp
      have h3 : (Fintype.card ι : ℝ) ≤ Fintype.card ι * log N ^ 8 :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hL8
      rw [h2]
      linarith
  let S (i : ι) : Finset ℕ :=
    (if c i = 0 then ∅ else {c i}) ∪ univ.biUnion fun j => T (i, j)
  have memS (i : ι) (x : ℕ) : x ∈ S i ↔ (x = c i ∧ c i ≠ 0) ∨ ∃ j, x ∈ T (i, j) := by
    simp only [S, mem_union, mem_biUnion, mem_univ, true_and]
    by_cases h0 : c i = 0 <;> simp [h0]
  have new (q : ι × Fin 4) (x : ℕ) (hx : x ∈ T q) : x ∉ X ∧ ∀ j, x ≠ c j := by
    have := (hTx q x hx).1
    simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at this
    exact ⟨this.1, fun j e => this.2 j e.symm⟩
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h2 := hw i
    have h3 := hc i
    exact fill_around (c := c i) (T := fun j => T (i, j)) (by omega) (by omega)
      (fun j => hT (i, j)) (fun j k x hj hk => congrArg Prod.snd (hTd _ _ x hj hk))
      (fun j hj => (new _ _ hj).2 i rfl) (memS i)
  · exact fun i hi => (memS i _).2 (Or.inl ⟨rfl, hi⟩)
  · intro i x hx
    rcases (memS i x).1 hx with ⟨h, _⟩ | ⟨j, hj⟩
    · exact Or.inl h
    · exact Or.inr ⟨(new _ _ hj).1, (new _ _ hj).2, (weaken 4).trans (hTx _ _ hj).2.1,
        (hTx _ _ hj).2.2⟩
  · intro i
    have h1 : #(S i) ≤ 1 + ∑ j, #(T (i, j)) := by
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_biUnion_le)
      split <;> simp
    have h2 : (#(S i) : ℝ) ≤ 1 + ∑ j, (#(T (i, j)) : ℝ) := by exact_mod_cast h1
    have h3 : ∑ j, (#(T (i, j)) : ℝ) ≤ ∑ _j : Fin 4, B * log (N : ℝ) ^ 8 :=
      sum_le_sum fun j _ => hTc (i, j)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  · intro i j x hi hj
    rcases (memS i x).1 hi with ⟨h, h0⟩ | ⟨k, hk⟩ <;> rcases (memS j x).1 hj with ⟨h', _⟩ | ⟨l, hl⟩
    · exact hinj i j (h ▸ h') h0
    · exact absurd h ((new _ _ hl).2 i)
    · exact absurd h' ((new _ _ hk).2 j)
    · exact congrArg Prod.fst (hTd _ _ x hk hl)

/-- Finitely many squares of side `L`, each cut into `q^2` cells of side about `N = L / q`. Every
element of `F` is used, and all other sides avoid `X`. -/
theorem many_squares_log : ∃ (N₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ N ≥ N₀, 1 ≤ log (N : ℝ) ∧
    ∀ q L : ℕ, N = L / q → 1 ≤ q → q ≤ N →
    ∀ {κ : Type} [Fintype κ] [Nonempty κ], ∀ F X : Finset ℕ,
    #F ≤ q ^ 2 → (∀ x ∈ F, 1 ≤ x ∧ 4 * x ≤ N) →
    #X + C * Fintype.card κ * q ^ 2 * log N ^ 8 ≤ N / (C * log N ^ 13) →
    ∃ S : κ → Finset ℕ, (∀ a, TilesRect L L (S a)) ∧ (∀ x ∈ F, ∃ a, x ∈ S a) ∧
      (∀ a, ∀ x ∈ S a, x ∈ F ∨ (x ∉ X ∧ 2 * x ≤ N)) ∧
      (∀ a, ∀ x ∈ S a, 1 ≤ x ∧ x < L) ∧
      (∑ a, (#(S a) : ℝ) ≤ C * Fintype.card κ * q ^ 2 * log N ^ 8) ∧
      (∀ a b x, x ∈ S a → x ∈ S b → a = b) := by
  classical
  obtain ⟨N₀, C, hC, H⟩ := stage_log
  refine ⟨max N₀ 1, C, hC, fun N hN' => ?_⟩
  obtain ⟨hN0, hNpos⟩ := max_le_iff.mp hN'
  obtain ⟨hlog, H⟩ := H N hN0
  refine ⟨hlog, ?_⟩
  intro q L hN hq hqN κ _ _ F X hFc hF hX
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
  have hcard2 : (Fintype.card ι : ℝ) = Fintype.card κ * q ^ 2 := by exact_mod_cast hcard
  obtain ⟨c, hc1, hc2, hc3⟩ := assign (ι := ι) F (by omega)
  have hcq (i : ι) : 4 * c i ≤ N := by
    rcases hc1 i with h | h
    · omega
    · exact (hF _ h).2
  obtain ⟨S, hS, hSc, hSx, hSn, hSd⟩ := H (fun i : ι => len i.2.1) (fun i => len i.2.2) c X
    (fun i => ⟨(hlen i.2.1).1, (hlen i.2.1).2.1, (hlen i.2.2).1, (hlen i.2.2).2.1⟩)
    hcq hc3 (by rw [hcard2, ← mul_assoc]; exact hX)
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
    · exact Or.inr ⟨h.1, h.2.2.2⟩
  · intro a x hx
    have h0 := pos a x hx
    refine ⟨h0, ?_⟩
    obtain ⟨g, hg⟩ := (memT a x).1 hx
    rcases hSx _ x hg with h | h
    · have := hcq (a, g); omega
    · have := h.2.2.2; omega
  · calc
      ∑ a, (#(T a) : ℝ) ≤ ∑ a, ∑ g : G, (#(S (a, g)) : ℝ) :=
        sum_le_sum fun a _ => by exact_mod_cast card_biUnion_le
      _ = ∑ i : ι, (#(S i) : ℝ) := (Fintype.sum_prod_type (fun i : ι => (#(S i) : ℝ))).symm
      _ ≤ ∑ _i : ι, C * log (N : ℝ) ^ 8 := sum_le_sum fun i _ => hSn i
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, hcard2]
        ring
  · intro a b x ha hb
    obtain ⟨g, hg⟩ := (memT a x).1 ha
    obtain ⟨g', hg'⟩ := (memT b x).1 hb
    exact congrArg Prod.fst (hSd _ _ x hg hg')

/-- `K n (log N)^21 ≤ N` as soon as `N` is a large constant times `n (log 2n)^21`. -/
theorem log_room (K : ℝ) (hK : 0 ≤ K) : ∃ D : ℝ, 0 < D ∧ ∀ n N : ℕ, 1 ≤ n →
    D * (n * log (2 * n) ^ 21) ≤ N → K * n * log N ^ 21 ≤ N := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventually_log_pow K 21 (show (0 : ℝ) < 1 / 2 by norm_num))
  have h2 : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  refine ⟨2 ^ 21 * (K + N₁ + 1), by positivity, fun n N hn hD => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 / 2 ≤ log (2 * (n : ℝ)) := h2.trans (log_le_log (by norm_num) (by linarith))
  have hl21 : (1 / 2 : ℝ) ^ 21 ≤ log (2 * (n : ℝ)) ^ 21 := pow_le_pow_left₀ (by norm_num) hl 21
  have hN1 : (N₁ : ℝ) + 1 ≤ N := by
    refine le_trans ?_ hD
    have h3 : (1 : ℝ) * (1 / 2) ^ 21 ≤ n * log (2 * n) ^ 21 :=
      mul_le_mul hn1 hl21 (by positivity) (by linarith)
    calc (N₁ : ℝ) + 1 ≤ K + N₁ + 1 := by linarith
      _ = 2 ^ 21 * (K + N₁ + 1) * (1 * (1 / 2) ^ 21) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hN0 : (1 : ℝ) ≤ N := by linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)]
  rcases le_or_gt ((n : ℝ) ^ 2) N with h | h
  · have h3 := hN₁ N (by exact_mod_cast (by linarith : (N₁ : ℝ) ≤ N))
    rw [← sqrt_eq_rpow] at h3
    calc K * n * log N ^ 21 = n * (K * log N ^ 21) := by ring
      _ ≤ √N * √N := mul_le_mul (le_sqrt_of_sq_le h) h3
          (mul_nonneg hK (pow_nonneg (log_natCast_nonneg N) 21)) (sqrt_nonneg _)
      _ = N := mul_self_sqrt (by linarith)
  · have h3 : log (N : ℝ) ≤ 2 * log (2 * n) := by
      have h4 := log_le_log (by linarith) h.le
      rw [log_pow] at h4
      have h5 : log (n : ℝ) ≤ log (2 * n) := log_le_log (by linarith) (by linarith)
      push_cast at h4
      linarith
    have h4 := pow_le_pow_left₀ (log_natCast_nonneg N) h3 21
    calc K * n * log N ^ 21 ≤ K * n * (2 * log (2 * n)) ^ 21 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ 21 * K * (n * log (2 * n) ^ 21) := by ring
      _ ≤ 2 ^ 21 * (K + N₁ + 1) * (n * log (2 * n) ^ 21) :=
          mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)])
            (by positivity)
      _ ≤ _ := hD

/-- **Theorem 3** with the bound `C n^(3/2) (log 2n)^21`. -/
theorem prescribed_log : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ F ⊆ Icc 1 n, ∀ L : ℕ,
    C * ((n : ℝ) ^ ((3 : ℝ) / 2) * log (2 * n) ^ 21) ≤ L →
    ∃ S : Finset ℕ, TilesRect L L S ∧ 1 < #S ∧ S.filter (· ≤ n) = F := by
  obtain ⟨N₀, B, hB, H⟩ := many_squares_log
  obtain ⟨D, hD, hroom⟩ := log_room (B * (1 + 4 * B)) (by positivity)
  have h2 : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  -- `E` makes the cells large enough.
  set E : ℝ := D + 2 ^ 21 * (N₀ + 4) with hE
  have hE0 : 0 < E := by positivity
  refine ⟨2 * (E + 2 ^ 21), by positivity, fun n hn F hF L hL => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 1 / 2 ≤ log (2 * (n : ℝ)) := h2.trans (log_le_log (by norm_num) (by linarith))
  have hl21 : (1 / 2 : ℝ) ^ 21 ≤ log (2 * (n : ℝ)) ^ 21 := pow_le_pow_left₀ (by norm_num) hl 21
  set m := (n : ℝ) * log (2 * n) ^ 21 with hm
  have hm1 : (n : ℝ) ≤ 2 ^ 21 * m := by
    have h3 := mul_le_mul_of_nonneg_left hl21 hn0.le
    calc (n : ℝ) = 2 ^ 21 * (n * (1 / 2) ^ 21) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hm0 : 0 < m := by linarith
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
  have hN : E * m ≤ (L / q : ℕ) := by
    have hqr : (q : ℝ) ≤ 2 * √n := by
      rw [show 2 * √(n : ℝ) = √(4 * n) by
        rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      exact le_sqrt_of_sq_le (by exact_mod_cast hq2)
    have hlt : (L : ℝ) < q * ((L / q : ℕ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ L hq0
    have e : (n : ℝ) ^ ((3 : ℝ) / 2) = √n * n := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, rpow_add hn0, rpow_one, ← sqrt_eq_rpow]
    have hs : 0 < √(n : ℝ) := sqrt_pos.mpr hn0
    have h3 : √n * ((E + 2 ^ 21) * m) < √n * ((L / q : ℕ) + 1) := by
      have h4 : (q : ℝ) * ((L / q : ℕ) + 1) ≤ 2 * √n * ((L / q : ℕ) + 1) :=
        mul_le_mul_of_nonneg_right hqr (by positivity)
      rw [e] at hL
      have e2 : 2 * (E + 2 ^ 21) * (√(n : ℝ) * n * log (2 * n) ^ 21) =
          2 * (√n * ((E + 2 ^ 21) * m)) := by rw [hm]; ring
      rw [e2] at hL
      linarith
    have h4 := lt_of_mul_lt_mul_left h3 hs.le
    rw [add_mul] at h4
    linarith
  set N := L / q with hNdef
  have hDm : D * m ≤ N := (mul_le_mul_of_nonneg_right
    (by rw [hE]; exact le_add_of_nonneg_right (by positivity)) hm0.le).trans hN
  have hbig : ((N₀ + 4) * n : ℝ) ≤ N := by
    calc ((N₀ : ℝ) + 4) * n ≤ (N₀ + 4) * (2 ^ 21 * m) :=
          mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = 2 ^ 21 * (N₀ + 4) * m := by ring
      _ ≤ E * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
      _ ≤ N := hN
  have hbig : (N₀ + 4) * n ≤ N := by exact_mod_cast hbig
  have hN0 : N₀ ≤ N := by nlinarith
  have hN4 : 4 * n ≤ N := by nlinarith
  obtain ⟨hlog, H⟩ := H N hN0
  have hqN : q ≤ N := (Nat.le_self_pow (by norm_num) q).trans (hq2.trans hN4)
  obtain ⟨S, h1, h2, h3, h4, -, -⟩ := H q L hNdef hq0 hqN (κ := Unit) F (Icc 1 n)
    ((card_le_card hF).trans (by simpa using hq1.le))
    (fun x hx => by have := mem_Icc.mp (hF hx); omega) <| by
      have h5 := hroom n N hn hDm
      have hlog8 : 1 ≤ log (N : ℝ) ^ 8 := one_le_pow₀ hlog
      have hq2' : (q : ℝ) ^ 2 ≤ 4 * n := by exact_mod_cast hq2
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ h5
      rw [Nat.card_Icc, Nat.add_sub_cancel, Fintype.card_unit, Nat.cast_one, mul_one]
      have h6 : (n : ℝ) + B * q ^ 2 * log N ^ 8 ≤ (1 + 4 * B) * n * log N ^ 8 := by
        have h7 : (n : ℝ) ≤ n * log N ^ 8 := le_mul_of_one_le_right hn0.le hlog8
        have h8 : B * (q : ℝ) ^ 2 * log N ^ 8 ≤ B * (4 * n) * log N ^ 8 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2' (by linarith))
            (by positivity)
        linarith
      calc _ ≤ (1 + 4 * B) * n * log N ^ 8 * (B * log N ^ 13) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = _ := by ring
  have hL0 : 0 < L := by
    have := Nat.div_le_self L q
    omega
  refine ⟨S (), h1 (), one_lt_card_of_tiles hL0 (h1 ()) fun x hx => (h4 () x hx).2, ?_⟩
  ext a
  simp only [mem_filter]
  constructor
  · rintro ⟨ha, han⟩
    rcases h3 () a ha with h | h
    · exact h
    · exact absurd (mem_Icc.mpr ⟨(h4 () a ha).1, han⟩) h.1
  · exact fun ha => ⟨(h2 a ha).choose_spec, (mem_Icc.mp (hF ha)).2⟩

end StrongFilling
