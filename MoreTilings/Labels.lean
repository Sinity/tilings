module

public import StrongFilling.Stage
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-!
# Filling infinitely many levels of rectangles

Level `j` consists of finitely many rectangles with sides between `N j` and `2 N j`.
`levels` tiles all of them so that side `n` is used on exactly `f n` levels, and at most
once on each level. The condition is that the sides with `f n = 0`, together with all
squares that can have been used so far, leave room for the filling lemma.

At level `j` one square, the centre, is chosen by a schedule: its side is the first
coordinate of the pair with number `j`, if a copy of that side is still owed. All other
squares of the level have sides that were never used before.
-/

@[expose] public section

namespace MoreTilings
open Finset SquareTilings

/-- The largest number of squares that one rectangle of size about `N` needs. -/
noncomputable def cost (C : ℝ) (N : ℕ) : ℝ := C * Real.log N ^ 8

/-- The largest number of sides that may be used or forbidden. -/
noncomputable def room (C : ℝ) (N : ℕ) : ℝ := N / (C * Real.log N ^ 13)

/-- A bound `N / (log N)^14` for the sides with `f n = 0` leaves space for further squares. -/
theorem room_of_zeros {C : ℝ} (hC : 1 ≤ C) (A : ℝ) : ∃ N₁ : ℕ, ∀ N ≥ N₁,
    1 ≤ Real.log N ∧ N / Real.log N ^ 14 + A * Real.log N ^ 10 ≤ room C N := by
  have ht : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, h⟩ := Filter.eventually_atTop.mp ((ht.eventually_ge_atTop (2 * C)).and
    (StrongFilling.eventually_log_pow (2 * C * A) 23 one_pos))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := h N hN
  rw [Real.rpow_one] at h2
  have hL : 0 < Real.log (N : ℝ) := by linarith
  refine ⟨by linarith, ?_⟩
  have h3 : (N : ℝ) / Real.log N ^ 14 ≤ N / (2 * C * Real.log N ^ 13) := by
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) ?_
    rw [pow_succ' (Real.log (N : ℝ)) 13]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h4 : A * Real.log (N : ℝ) ^ 10 ≤ N / (2 * C * Real.log N ^ 13) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = 2 * C * A * Real.log (N : ℝ) ^ 23 := by ring
      _ ≤ N := h2
  have h5 : room C N = N / (2 * C * Real.log N ^ 13) + N / (2 * C * Real.log N ^ 13) := by
    unfold room
    field_simp
    norm_num
  rw [h5]
  exact add_le_add h3 h4

/-- A bound `N ^ (97 / 100) / 2` for the sides with `f n = 0` is enough too. -/
theorem half_power_le : ∃ N₂ : ℕ, ∀ N ≥ N₂,
    (N : ℝ) ^ ((97 : ℝ) / 100) / 2 ≤ N / Real.log N ^ 14 := by
  obtain ⟨N₂, h⟩ := Filter.eventually_atTop.mp
    (StrongFilling.eventually_log_pow 1 14 (show (0 : ℝ) < 3 / 100 by norm_num))
  refine ⟨max N₂ 2, fun N hN => ?_⟩
  have h2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast h2)
  have h3 := h N ((le_max_left _ _).trans hN)
  rw [one_mul] at h3
  rw [le_div_iff₀ (by positivity)]
  have h4 : 0 ≤ (N : ℝ) ^ ((97 : ℝ) / 100) := by positivity
  calc (N : ℝ) ^ ((97 : ℝ) / 100) / 2 * Real.log N ^ 14
      ≤ (N : ℝ) ^ ((97 : ℝ) / 100) * (N : ℝ) ^ ((3 : ℝ) / 100) :=
        mul_le_mul (by linarith) h3 (by positivity) h4
    _ = N := by rw [← Real.rpow_add hN0]; norm_num

/-- One level. `U` contains the used sides and `t n` counts the uses of side `n`. The side
`m` is used on this level if a copy of it is owed and it is small enough. -/
theorem level_step : ∃ (N₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ N ≥ N₀, ∀ {ι : Type} [Fintype ι] (w h : ι → ℕ)
    (f : ℕ → ℕ∞) (U : Finset ℕ) (t : ℕ → ℕ) (m : ℕ),
    (∀ i, N ≤ w i ∧ w i ≤ 2 * N ∧ N ≤ h i ∧ h i ≤ 2 * N) →
    (∀ n, n ∉ U → t n = 0) →
    (U.card : ℝ) + ((Icc 1 N).filter (f · = 0)).card + Fintype.card ι * cost C N
      ≤ room C N →
    ∃ S : ι → Finset ℕ, (∀ i, TilesRect (w i) (h i) (S i)) ∧
      (∀ i j x, x ∈ S i → x ∈ S j → i = j) ∧
      (∀ i, ∀ x ∈ S i, (t x : ℕ∞) < f x) ∧
      (Nonempty ι → 1 ≤ m → 4 * m ≤ N → (t m : ℕ∞) < f m → ∃ i, m ∈ S i) ∧
      ((univ.biUnion S).card : ℝ) ≤ Fintype.card ι * cost C N := by
  classical
  obtain ⟨N₀, C, hC, H⟩ := StrongFilling.stage_log
  refine ⟨N₀, C, hC, ?_⟩
  intro N hN ι _ w h f U t m hw ht hroom
  let ok : Prop := 1 ≤ m ∧ 4 * m ≤ N ∧ (t m : ℕ∞) < f m
  let c (i : ι) : ℕ := if ok ∧ ∀ i', Fintype.equivFin ι i ≤ Fintype.equivFin ι i' then m else 0
  have hc (i : ι) (h0 : c i ≠ 0) :
      c i = m ∧ ok ∧ ∀ i', Fintype.equivFin ι i ≤ Fintype.equivFin ι i' := by
    by_cases h : ok ∧ ∀ i', Fintype.equivFin ι i ≤ Fintype.equivFin ι i'
    · exact ⟨ite_eq_left h, h⟩
    · exact absurd (ite_eq_right h) h0
  obtain ⟨S, h1, h2, h3, h4, h5⟩ := (H N hN).2 w h c (U ∪ (Icc 1 N).filter (f · = 0)) hw
    (fun i => by
      by_cases h0 : c i = 0
      · simp [h0]
      · rw [(hc i h0).1]; exact (hc i h0).2.1.2.1)
    (fun i j hij h0 => (Fintype.equivFin ι).injective
      (le_antisymm ((hc i h0).2.2 j) ((hc j (hij ▸ h0)).2.2 i)))
    (by
      have : ((U ∪ (Icc 1 N).filter (f · = 0)).card : ℝ) ≤
          U.card + ((Icc 1 N).filter (f · = 0)).card := by exact_mod_cast card_union_le _ _
      unfold cost room at hroom
      linarith)
  refine ⟨S, h1, h5, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨_, _, hb, -⟩ := h1 i
    have hx1 := (hb x hx).1
    rcases h3 i x hx with h | ⟨hX, -, -, hxN⟩
    · obtain ⟨e, hok, -⟩ := hc i (by omega)
      rw [h, e]
      exact hok.2.2
    · simp only [mem_union, mem_filter, mem_Icc, not_or, not_and] at hX
      rw [ht x hX.1]
      exact_mod_cast pos_iff_ne_zero.mpr (hX.2 ⟨hx1, by omega⟩)
  · intro hne hm1 hmN hmt
    obtain ⟨i, -, hi⟩ := exists_min_image univ (Fintype.equivFin ι) univ_nonempty
    have hci : c i = m := ite_eq_left ⟨⟨hm1, hmN, hmt⟩, fun i' => hi i' (mem_univ _)⟩
    exact ⟨i, hci ▸ h2 i (by omega)⟩
  · have e1 : ((univ.biUnion S).card : ℝ) ≤ ∑ i, ((S i).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine e1.trans ((sum_le_sum fun i _ => h4 i).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    rfl

/-- **All levels.** Side `n` is used on exactly `f n` levels, at most once on each. -/
theorem levels : ∃ (N₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (κ : ℕ → Type) [∀ j, Fintype (κ j)] (N : ℕ → ℕ)
    (w h : ∀ j, κ j → ℕ) (f : ℕ → ℕ∞) (j₀ : ℕ),
    (∀ j, N₀ ≤ N j) → (∀ j ≥ j₀, Nonempty (κ j)) → (∀ n, ∃ j₁, ∀ j ≥ j₁, n ≤ N j) →
    (∀ j i, N j ≤ w j i ∧ w j i ≤ 2 * N j ∧ N j ≤ h j i ∧ h j i ≤ 2 * N j) →
    (∀ j, (((Icc 1 (N j)).filter (f · = 0)).card : ℝ) +
      ∑ l ∈ range (j + 1), Fintype.card (κ l) * cost C (N l) ≤ room C (N j)) →
    ∃ S : ∀ j, κ j → Finset ℕ, (∀ j i, TilesRect (w j i) (h j i) (S j i)) ∧
      (∀ j i i' x, x ∈ S j i → x ∈ S j i' → i = i') ∧
      ∀ n, 1 ≤ n → {j | ∃ i, n ∈ S j i}.encard = f n := by
  classical
  obtain ⟨N₀, C, hC, H⟩ := level_step
  refine ⟨N₀, C, hC, ?_⟩
  intro κ _ N w h f j₀ hN hne hlim hw hroom
  -- the state before level `j`: used sides and number of uses
  let I (j : ℕ) (s : Finset ℕ × (ℕ → ℕ)) : Prop := (∀ n, n ∉ s.1 → s.2 n = 0) ∧
    (s.1.card : ℝ) ≤ ∑ l ∈ range j, Fintype.card (κ l) * cost C (N l)
  let P (j : ℕ) (s : Finset ℕ × (ℕ → ℕ)) (S : κ j → Finset ℕ) : Prop :=
    (∀ i, TilesRect (w j i) (h j i) (S i)) ∧ (∀ i i' x, x ∈ S i → x ∈ S i' → i = i') ∧
    (∀ i, ∀ x ∈ S i, (s.2 x : ℕ∞) < f x) ∧
    (Nonempty (κ j) → 1 ≤ (Nat.unpair j).1 → 4 * (Nat.unpair j).1 ≤ N j →
      (s.2 (Nat.unpair j).1 : ℕ∞) < f (Nat.unpair j).1 → ∃ i, (Nat.unpair j).1 ∈ S i) ∧
    ((univ.biUnion S).card : ℝ) ≤ Fintype.card (κ j) * cost C (N j)
  have ex : ∀ j s, ∃ S : κ j → Finset ℕ, I j s → P j s S := by
    intro j s
    by_cases hs : I j s
    · obtain ⟨S, hS⟩ := H (N j) (hN j) (w j) (h j) f s.1 s.2 (Nat.unpair j).1 (hw j) hs.1 (by
        have h1 := hroom j
        rw [sum_range_succ] at h1
        linarith [hs.2])
      exact ⟨S, fun _ => hS⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hs⟩
  choose F hF using ex
  let next (j : ℕ) (s : Finset ℕ × (ℕ → ℕ)) : Finset ℕ × (ℕ → ℕ) :=
    (s.1 ∪ univ.biUnion (F j s), fun n => s.2 n + if ∃ i, n ∈ F j s i then 1 else 0)
  let s (j : ℕ) : Finset ℕ × (ℕ → ℕ) := Nat.rec (∅, fun _ => 0) next j
  have hs1 (j : ℕ) : s (j + 1) = next j (s j) := rfl
  have hI : ∀ j, I j (s j) := by
    intro j
    induction j with
    | zero => exact ⟨fun _ _ => rfl, by simp [s]⟩
    | succ j ih =>
      have hP := hF j (s j) ih
      rw [hs1]
      refine ⟨fun n hn => ?_, ?_⟩
      · simp only [next, mem_union, mem_biUnion, mem_univ, true_and, not_or] at hn ⊢
        rw [ih.1 n hn.1, ite_eq_right hn.2]
      · have h1 : (((s j).1 ∪ univ.biUnion (F j (s j))).card : ℝ) ≤
            (s j).1.card + (univ.biUnion (F j (s j))).card := by
          exact_mod_cast card_union_le _ _
        rw [sum_range_succ]
        exact h1.trans (add_le_add ih.2 hP.2.2.2.2)
  have hP (j : ℕ) := hF j (s j) (hI j)
  refine ⟨fun j => F j (s j), fun j => (hP j).1, fun j => (hP j).2.1, ?_⟩
  intro n hn
  let J : Set ℕ := {j | ∃ i, n ∈ F j (s j) i}
  -- the counter is the number of earlier levels that use `n`
  have count : ∀ j, (s j).2 n = ((range j).filter (· ∈ J)).card := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [hs1, range_add_one, filter_insert]
      change (s j).2 n + (if j ∈ J then 1 else 0) = _
      split
      · rw [card_insert_of_notMem (by simp), ih]
      · rw [ih, add_zero]
  have le : ∀ j, (((range j).filter (· ∈ J)).card : ℕ∞) ≤ f n := by
    intro j
    rw [← count]
    induction j with
    | zero => simp [s]
    | succ j ih =>
      rw [hs1]
      change (((s j).2 n + (if j ∈ J then 1 else 0) : ℕ) : ℕ∞) ≤ f n
      split
      · rename_i hj
        obtain ⟨i, hi⟩ := hj
        have := (hP j).2.2.1 i n hi
        push_cast
        exact Order.add_one_le_of_lt this
      · simpa using ih
  -- a finite set of levels lies before some level
  have fin (hJ : J.Finite) : ∃ j₁, ∀ j ≥ j₁, J.encard = (((range j).filter (· ∈ J)).card : ℕ∞) := by
    obtain ⟨b, hb⟩ := hJ.bddAbove
    refine ⟨b + 1, fun j hj => ?_⟩
    rw [← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext l
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨fun hl => ⟨by have := hb hl; omega, hl⟩, fun hl => hl.2⟩
  change J.encard = f n
  apply le_antisymm
  · by_cases hJ : J.Finite
    · obtain ⟨j₁, h1⟩ := fin hJ
      rw [h1 j₁ le_rfl]
      exact le j₁
    · rw [Set.encard_eq_top_iff.mpr hJ]
      refine (ENat.eq_top_iff_forall_ge.mpr fun a => ?_).ge
      obtain ⟨T, hT, hTa⟩ := Set.Infinite.exists_subset_card_eq hJ a
      obtain ⟨b, hb⟩ := T.bddAbove
      refine le_trans ?_ (le (b + 1))
      rw [← hTa]
      exact_mod_cast card_le_card fun l hl => mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (hb hl)), hT hl⟩
  · by_contra! hlt
    have hJ : J.Finite := Set.encard_ne_top_iff.mp (ne_top_of_lt hlt)
    obtain ⟨j₁, h1⟩ := fin hJ
    obtain ⟨j₂, h2⟩ := hlim (4 * n)
    obtain ⟨b, hb⟩ := hJ.bddAbove
    let k := j₀ + j₁ + j₂ + b + 1
    let j := Nat.pair n k
    have hkj : k ≤ j := Nat.right_le_pair n k
    have hu : (Nat.unpair j).1 = n := by simp [j]
    have hmem : j ∈ J := by
      have := (hP j).2.2.2.1 (hne j (by omega))
      rw [hu] at this
      exact this hn (h2 j (by omega)) (by
        rw [count, ← h1 j (by omega)]
        exact hlt)
    have := hb hmem
    omega

end MoreTilings
