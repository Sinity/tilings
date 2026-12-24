module

public import StrongFilling.Step
import Mathlib.Tactic

/-!
# The filling lemma with a logarithmic loss (Lemmas 2 and 3)

`exists_fill` is Lemma 3, by strong induction from the filling lemma `SquareTilings.avoiding`.
`strong_filling` is Lemma 2: any number of rectangles, with sides in `[N/4, 4N]`.
-/

@[expose] public section

namespace StrongFilling

open Finset Real Filter SquareTilings

/-- **Lemma 3.** -/
theorem exists_fill : ∃ (N₁ : ℕ) (A A' c : ℝ), 0 < A ∧ 0 < A' ∧ 0 < c ∧
    ∀ N ≥ N₁, 1 ≤ log (N : ℝ) ∧ Fill A A' c N := by
  obtain ⟨N₀, H⟩ := avoiding
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((eventually_ge_atTop (max N₀ 1)).and
    ((ht.eventually_ge_atTop 1).and
      (((tendsto_rpow_atTop (show (0 : ℝ) < 96 / 100 by norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 32)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_large.and (eventually_ge_atTop (max (N₁ ^ 2) 1)))
  have hn2 : (1 : ℝ) ≤ N₂ := by exact_mod_cast (le_max_right _ _).trans (hN₂ N₂ le_rfl).2
  have hn20 : (0 : ℝ) < N₂ := by linarith
  refine ⟨N₁, 2 * (N₂ : ℝ) ^ ((3 : ℝ) / 100), 16 * (N₂ : ℝ) ^ ((1 : ℝ) / 100),
    (N₂ : ℝ) ^ (-(5 : ℝ) / 1000), by positivity, by positivity, by positivity, fun N hN =>
    ⟨(hN₁ N hN).2.1, ?_⟩⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  obtain ⟨hN0, hL, h32⟩ := hN₁ N hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN0
  have hn0 : (0 : ℝ) < N := by linarith
  rcases le_or_gt N₂ N with h2 | h2
  · refine fill_step (by positivity) (by positivity) (by positivity) (hN₂ N h2).1 ?_
      fun N' hlt hroot => ih N' hlt ?_
    · have h3 : (N₂ : ℝ) ^ ((3 : ℝ) / 100) * (N₂ : ℝ) ^ ((1 : ℝ) / 100) ≤
          (N : ℝ) ^ ((4 : ℝ) / 100) := by
        rw [← rpow_add hn20]
        norm_num only
        exact rpow_le_rpow hn20.le (by exact_mod_cast h2) (by norm_num)
      linarith
    · have h3 : ((N₁ : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        refine rpow_le_rpow (by positivity) ?_ (by norm_num)
        exact_mod_cast (le_max_left _ _).trans (hN₂ N h2).2
      rw [← sqrt_eq_rpow, sqrt_sq (Nat.cast_nonneg _)] at h3
      exact_mod_cast h3.trans hroot
  · intro U V hU hV _ hU' hV' X hX
    have h2' : (N : ℝ) ≤ N₂ := by exact_mod_cast h2.le
    have h4 {U : ℕ} (h : (U : ℝ) ≤ (3 + 1 / log N) * N) : U ≤ 4 * N := by
      have h5 : 1 / log (N : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hL
      have h6 : (U : ℝ) ≤ 4 * N := h.trans (mul_le_mul_of_nonneg_right (by linarith) hn0.le)
      exact_mod_cast h6
    have hXc : (#X : ℝ) ≤ 1 / 2 * (N : ℝ) ^ ((97 : ℝ) / 100) := by
      have e : (N : ℝ) = (N : ℝ) ^ ((97 : ℝ) / 100) * (N : ℝ) ^ ((3 : ℝ) / 100) := by
        rw [← rpow_add hn0]
        norm_num
      have h5 : 2 * (N : ℝ) ^ ((3 : ℝ) / 100) ≤ 2 * (N₂ : ℝ) ^ ((3 : ℝ) / 100) * log N ^ 13 := by
        calc _ ≤ 2 * (N₂ : ℝ) ^ ((3 : ℝ) / 100) :=
              mul_le_mul_of_nonneg_left (rpow_le_rpow hn0.le h2' (by norm_num)) (by norm_num)
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
      have h6 := (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg #X)).trans hX
      have h7 : (0 : ℝ) < (N : ℝ) ^ ((3 : ℝ) / 100) := by positivity
      refine le_of_mul_le_mul_right ?_ h7
      linarith
    obtain ⟨S, h5, h6, h7, -⟩ := H N ((le_max_left _ _).trans hN0) (ι := Unit) (fun _ => U)
      (fun _ => V) X (fun _ => ⟨by omega, h4 hU', by omega, h4 hV'⟩) <| by
        have e : (N : ℝ) ^ ((97 : ℝ) / 100) =
            (N : ℝ) ^ ((96 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
          rw [← rpow_add hn0]
          norm_num
        have h7 := mul_le_mul_of_nonneg_right h32
          (by positivity : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 100))
        simp only [Function.comp_apply] at h7
        rw [← e] at h7
        simp only [Fintype.card_unit, Nat.cast_one, mul_one]
        linarith
    refine ⟨S (), h5 (), fun x hx => ⟨(h6 () x hx).1, ?_, (h6 () x hx).2.2⟩, ?_⟩
    · have h8 : (N : ℝ) ^ ((995 : ℝ) / 1000) ≤ x := by
        refine (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg x)
          (by norm_num : 1000 ≠ 0)).1 ?_
        rw [← rpow_natCast ((N : ℝ) ^ ((995 : ℝ) / 1000)), ← rpow_mul hn0.le,
          show (995 : ℝ) / 1000 * ((1000 : ℕ) : ℝ) = ((995 : ℕ) : ℝ) by norm_num, rpow_natCast]
        exact_mod_cast (h6 () x hx).2.1
      calc (N₂ : ℝ) ^ (-(5 : ℝ) / 1000) * N ≤ (N : ℝ) ^ (-(5 : ℝ) / 1000) * N :=
            mul_le_mul_of_nonneg_right
              (rpow_le_rpow_of_nonpos hn0 h2' (by norm_num)) hn0.le
        _ = (N : ℝ) ^ ((995 : ℝ) / 1000) := by
            rw [← rpow_add_one hn0.ne']
            norm_num
        _ ≤ x := h8
        _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg x) (one_le_pow₀ hL)
    · calc (#(S ()) : ℝ) ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 100) := h7 ()
        _ ≤ 16 * (N₂ : ℝ) ^ ((1 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow hn0.le h2' (by norm_num)) (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)

theorem swap {w h : ℕ} {S : Finset ℕ} (H : TilesRect w h S) : TilesRect h w S := by
  obtain ⟨x, y, h1, h2⟩ := H
  refine ⟨y, x, fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.2, (h1 n hn).2.1⟩, fun u v hu hv => ?_⟩
  obtain ⟨n, ⟨h3, h4⟩, h5⟩ := h2 v u hv hu
  have e (m : ℕ) : Covers (y m) (x m) m u v ↔ Covers (x m) (y m) m v u := by
    unfold Covers
    tauto
  exact ⟨n, ⟨h3, (e n).mpr h4⟩, fun m hm => h5 m ⟨hm.1, (e m).mp hm.2⟩⟩

/-- One rectangle with sides in `[N/4, 4N]`. -/
theorem fill_rectangle : ∃ (N₁ : ℕ) (B : ℝ), 0 < B ∧ ∀ N ≥ N₁, ∀ w h : ℕ, N ≤ 4 * w → w ≤ 4 * N →
    N ≤ 4 * h → h ≤ 4 * N → ∀ X : Finset ℕ, #X * (B * log N ^ 13) ≤ N →
    ∃ S, TilesRect w h S ∧ (∀ x ∈ S, x ∉ X ∧ N ≤ B * (x * log N ^ 4) ∧ 2 * x ≤ N) ∧
      (#S : ℝ) ≤ B * log N ^ 8 := by
  classical
  obtain ⟨N₁, A, A', c, hA, hA', hc, H⟩ := exists_fill
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_log_pow (8 * 16 * 2 ^ 21 * (A * A')) 21 one_pos)
  set B := 8 * 2 ^ 13 * A + 16 * 2 ^ 8 * A' + 64 / c with hB
  have hB0 : 0 < B := by positivity
  refine ⟨max (4 * N₁) (max N₂ 4), B, hB0, ?_⟩
  -- It is enough to treat `w ≤ h`.
  suffices key : ∀ N ≥ max (4 * N₁) (max N₂ 4), ∀ w h : ℕ, w ≤ h → N ≤ 4 * w → h ≤ 4 * N →
      ∀ X : Finset ℕ, #X * (B * log N ^ 13) ≤ N →
      ∃ S, TilesRect w h S ∧ (∀ x ∈ S, x ∉ X ∧ N ≤ B * (x * log N ^ 4) ∧ 2 * x ≤ N) ∧
        (#S : ℝ) ≤ B * log N ^ 8 by
    intro N hN w h h1 h2 h3 h4 X hX
    rcases le_total w h with hwh | hwh
    · exact key N hN w h hwh h1 h4 X hX
    · obtain ⟨S, h5, h6⟩ := key N hN h w hwh h3 h2 X hX
      exact ⟨S, swap h5, h6⟩
  intro N hN w h hwh hw hh X hX
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨hN1, hN2, hN4⟩ := hN
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hw' : (N : ℝ) ≤ 4 * w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := by linarith
  have hwN : (w : ℝ) ≤ 4 * N := by exact_mod_cast hwh.trans hh
  obtain ⟨hl1, hfill⟩ := H w (by omega)
  have hl0 : 0 < log (w : ℝ) := by linarith
  have hl : log (w : ℝ) ≤ 2 * log N := by
    rw [two_mul, ← log_mul (by linarith) (by linarith)]
    exact log_le_log hw0 (hwN.trans (mul_le_mul_of_nonneg_right hn (by linarith)))
  have hL : 0 < log (N : ℝ) := log_pos (by linarith)
  have hm : h / w ≤ 16 := Nat.div_le_of_le_mul (by omega)
  have hm' : ((h / w : ℕ) : ℝ) ≤ 16 := by exact_mod_cast hm
  obtain ⟨off, len, h1, h2, h3⟩ := axis (N := w) (V := h) (by omega)
  have hw0' : 0 < w := by omega
  set t := A' * log (w : ℝ) ^ 8 with htdef
  have ht : 0 ≤ t := by positivity
  have ht' : t ≤ A' * (2 * log N) ^ 8 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hl 8) hA'.le
  obtain ⟨S, hS, hd⟩ := fill_all (ι := Unit × Fin (h / w)) (t := t)
    (T := fun i S => TilesRect w (len i.2) S ∧ ∀ x ∈ S, x ∉ X ∧ c * w ≤ x * log w ^ 4 ∧
      8 * x ≤ w) ht <| by
    intro i Y hY
    have hcard : (#Y : ℝ) ≤ 16 * t := by
      refine hY.trans (mul_le_mul_of_nonneg_right ?_ ht)
      simpa using hm'
    have hlen : (len i.2 : ℝ) ≤ (3 + 1 / log w) * w := by
      have h4 : (len i.2 : ℝ) ≤ 2 * w := by exact_mod_cast (h1 i.2).2.1
      have h5 : 0 < 1 / log (w : ℝ) := by positivity
      exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) hw0.le)
    have hself : (w : ℝ) ≤ (3 + 1 / log w) * w := by
      have h5 : 0 < 1 / log (w : ℝ) := by positivity
      exact le_mul_of_one_le_left hw0.le (by linarith)
    obtain ⟨S, s1, s2, s3⟩ := hfill w (len i.2) le_rfl (h1 i.2).1 (Or.inl rfl) hself hlen (X ∪ Y) <| by
      have h4 : (#(X ∪ Y) : ℝ) ≤ #X + 16 * t := by
        have : (#(X ∪ Y) : ℝ) ≤ #X + #Y := by exact_mod_cast card_union_le X Y
        linarith
      have h5 : A * log (w : ℝ) ^ 13 ≤ A * (2 * log N) ^ 13 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hl 13) hA.le
      have h6 : #X * (A * (2 * log N) ^ 13) ≤ (N : ℝ) / 8 := by
        have h7 : 8 * 2 ^ 13 * A ≤ B := by
          have : 0 < 16 * 2 ^ 8 * A' + 64 / c := by positivity
          linarith
        have h8 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7
          (pow_nonneg hL.le 13)) (Nat.cast_nonneg #X)).trans hX
        have e : #X * (8 * 2 ^ 13 * A * log N ^ 13) = 8 * (#X * (A * (2 * log N) ^ 13)) := by ring
        rw [e] at h8
        linarith
      have h7 : 16 * t * (A * (2 * log N) ^ 13) ≤ (N : ℝ) / 8 := by
        have h8 := hN₂ N hN2
        rw [rpow_one] at h8
        have h9 : 16 * t * (A * (2 * log N) ^ 13) ≤
            16 * (A' * (2 * log N) ^ 8) * (A * (2 * log N) ^ 13) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have e : 8 * (16 * (A' * (2 * log N) ^ 8) * (A * (2 * log (N : ℝ)) ^ 13)) =
          8 * 16 * 2 ^ 21 * (A * A') * log N ^ 21 := by ring
        linarith
      calc _ ≤ (#X + 16 * t) * (A * (2 * log N) ^ 13) :=
            mul_le_mul h4 h5 (by positivity) (by positivity)
        _ ≤ _ := by
            rw [add_mul]
            linarith
    exact ⟨S, ⟨s1, fun x hx => ⟨fun h => (s2 x hx).1 (mem_union_left _ h), (s2 x hx).2⟩⟩, s3,
      fun x hx h => (s2 x hx).1 (mem_union_right _ h)⟩
  refine ⟨univ.biUnion S, grid (cut_one w) ⟨fun i => (h1 i).2.2, h2 hwh, h3⟩
    (fun i => (hS i).1.1) hd, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hx
    obtain ⟨h4, h5, h6⟩ := (hS i).1.2 x hi
    refine ⟨h4, ?_, by omega⟩
    have h7 : c * w ≤ x * (2 * log N) ^ 4 :=
      h5.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hl 4) (Nat.cast_nonneg x))
    have h8 : 64 / c ≤ B := by
      have : 0 < 8 * 2 ^ 13 * A + 16 * 2 ^ 8 * A' := by positivity
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h8 (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have h9 := mul_le_mul_of_nonneg_left hw' hc.le
    have e : (x : ℝ) * (2 * log N) ^ 4 = 16 * (x * log N ^ 4) := by ring
    rw [e] at h7
    linarith
  · calc (#(univ.biUnion S) : ℝ) ≤ ∑ i, (#(S i) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i : Unit × Fin (h / w), t := sum_le_sum fun i _ => (hS i).2
      _ = (h / w : ℕ) * t := by simp
      _ ≤ 16 * (A' * (2 * log N) ^ 8) := mul_le_mul hm' ht' ht (by norm_num)
      _ = 16 * 2 ^ 8 * A' * log N ^ 8 := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 < 8 * 2 ^ 13 * A + 64 / c := by positivity
          linarith

/-- **Lemma 2 (filling, strong form).** -/
theorem strong_filling : ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ N ≥ N₀, ∀ {ι : Type} [Fintype ι]
    (w h : ι → ℕ) (X : Finset ℕ),
    (∀ i, N ≤ 4 * w i ∧ w i ≤ 4 * N ∧ N ≤ 4 * h i ∧ h i ≤ 4 * N) →
    #X + C * Fintype.card ι * log N ^ 8 ≤ N / (C * log N ^ 13) →
    ∃ S : ι → Finset ℕ, (∀ i, TilesRect (w i) (h i) (S i)) ∧
      (∀ i, ∀ x ∈ S i, x ∉ X ∧ N / (C * log N ^ 4) ≤ x ∧ 2 * x ≤ N) ∧
      (∀ i, (#(S i) : ℝ) ≤ C * log N ^ 8) ∧
      (∀ i j x, x ∈ S i → x ∈ S j → i = j) := by
  classical
  obtain ⟨N₁, B, hB, H⟩ := fill_rectangle
  refine ⟨max N₁ 2, B, hB, fun N hN ι _ w h X hw hX => ?_⟩
  obtain ⟨hN1, hN2⟩ := max_le_iff.mp hN
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN2)
  rw [le_div_iff₀ (by positivity)] at hX
  obtain ⟨S, hS, hd⟩ := fill_all (ι := ι) (t := B * log (N : ℝ) ^ 8)
    (T := fun i S => TilesRect (w i) (h i) S ∧ ∀ x ∈ S, x ∉ X ∧
      N ≤ B * (x * log N ^ 4) ∧ 2 * x ≤ N) (by positivity) <| by
    intro i Y hY
    obtain ⟨h1, h2, h3, h4⟩ := hw i
    obtain ⟨S, s1, s2, s3⟩ := H N hN1 (w i) (h i) h1 h2 h3 h4 (X ∪ Y) <| by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hX
      have : (#(X ∪ Y) : ℝ) ≤ #X + #Y := by exact_mod_cast card_union_le X Y
      linarith
    exact ⟨S, ⟨s1, fun x hx => ⟨fun h => (s2 x hx).1 (mem_union_left _ h), (s2 x hx).2⟩⟩, s3,
      fun x hx h => (s2 x hx).1 (mem_union_right _ h)⟩
  refine ⟨S, fun i => (hS i).1.1, fun i x hx => ⟨((hS i).1.2 x hx).1, ?_, ((hS i).1.2 x hx).2.2⟩,
    fun i => (hS i).2, hd⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [((hS i).1.2 x hx).2.1]

/-- The same with smaller squares, of sides at most `N / 16`. -/
theorem strong_filling_small : ∃ (N₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ N ≥ N₀, ∀ {ι : Type} [Fintype ι]
    (w h : ι → ℕ) (X : Finset ℕ),
    (∀ i, N ≤ 4 * w i ∧ w i ≤ 4 * N ∧ N ≤ 4 * h i ∧ h i ≤ 4 * N) →
    #X + C * Fintype.card ι * log N ^ 8 ≤ N / (C * log N ^ 13) →
    ∃ S : ι → Finset ℕ, (∀ i, TilesRect (w i) (h i) (S i)) ∧
      (∀ i, ∀ x ∈ S i, x ∉ X ∧ 16 * x ≤ N) ∧ (∀ i j x, x ∈ S i → x ∈ S j → i = j) := by
  classical
  obtain ⟨N₁, C, hC, H⟩ := strong_filling
  refine ⟨8 * N₁ + 72, 1296 * C + 1, by linarith, fun N hN ι _ w h X hw hX => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = N / 8 := ⟨_, rfl⟩
  have hn9 : 9 ≤ n := by omega
  have hnN : N ≤ 9 * n := by omega
  have hnN' : 8 * n ≤ N := by omega
  have hdiv {u : ℕ} (h : u ≤ 4 * N) : u / n ≤ 36 := Nat.div_le_of_le_mul (by omega)
  have ax (V : ℕ) := axis (N := n) (V := V) (by omega)
  choose o l a1 a2 a3 using ax
  let κ : Type := Σ i, Fin (w i / n) × Fin (h i / n)
  have hκ : (Fintype.card κ : ℝ) ≤ 1296 * Fintype.card ι := by
    have h1 : Fintype.card κ ≤ ∑ _i : ι, 1296 := by
      rw [Fintype.card_sigma]
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul (hdiv (hw i).2.1) (hdiv (hw i).2.2.2)
    rw [sum_const, card_univ, smul_eq_mul, mul_comm] at h1
    exact_mod_cast h1
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hl0 : 0 < log (n : ℝ) := log_pos hn1
  have hl : log (n : ℝ) ≤ log N := log_le_log (by linarith) (by exact_mod_cast (by omega : n ≤ N))
  have hL0 : 0 < log (N : ℝ) := hl0.trans_le hl
  obtain ⟨S, h1, h2, -, h3⟩ := H n (by omega) (fun p : κ => l (w p.1) p.2.1)
    (fun p => l (h p.1) p.2.2) X
    (fun p => by
      have h4 := a1 (w p.1) p.2.1
      have h5 := a1 (h p.1) p.2.2
      omega) <| by
    calc #X + C * Fintype.card κ * log n ^ 8
        ≤ #X + C * (1296 * Fintype.card ι) * log N ^ 8 := by gcongr
      _ ≤ #X + (1296 * C + 1) * Fintype.card ι * log N ^ 8 := by
          have : 0 ≤ Fintype.card ι * log (N : ℝ) ^ 8 := by positivity
          linarith
      _ ≤ N / ((1296 * C + 1) * log N ^ 13) := hX
      _ ≤ 9 * n / ((1296 * C + 1) * log n ^ 13) := by
          gcongr
          exact_mod_cast hnN
      _ ≤ n / (C * log n ^ 13) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ n * log (n : ℝ) ^ 13 := by positivity
          nlinarith [mul_nonneg hC.le this]
  refine ⟨fun i => univ.biUnion fun q => S ⟨i, q⟩, fun i => ?_, fun i x hx => ?_,
    fun i j x hi hj => ?_⟩
  · have h4 := hw i
    exact grid ⟨fun a => (a1 (w i) a).2.2, a2 (w i) (by omega), a3 (w i)⟩
      ⟨fun a => (a1 (h i) a).2.2, a2 (h i) (by omega), a3 (h i)⟩ (fun q => h1 ⟨i, q⟩)
      fun q q' x hq hq' => eq_of_heq (Sigma.mk.inj (h3 _ _ x hq hq')).2
  · obtain ⟨q, -, hq⟩ := mem_biUnion.mp hx
    have h4 := h2 _ x hq
    exact ⟨h4.1, by omega⟩
  · obtain ⟨q, -, hq⟩ := mem_biUnion.mp hi
    obtain ⟨q', -, hq'⟩ := mem_biUnion.mp hj
    exact congrArg Sigma.fst (h3 _ _ x hq hq')

end StrongFilling
