module

public import SquareTilings.Quarter
import Mathlib.Tactic

/-!
# Theorem 1 by doubling the boards

The short proof printed in the paper. Step `0` fills one square of side `M` on each
board. Every later step doubles the boards with three new squares each. In each step
the smallest side not used so far goes into the middle of a new square, and the rest
is filled with unused sides. `Quarter` proves the same theorem with a growth bound.
-/

@[expose] public section

namespace SquareTilings
open Finset

/-- One step: tile new squares of side `W` with unused sides, among them the smallest
unused one. The boards grow from side `V`, which is `0` or `W`, to side `P W`. -/
theorem exists_place_smallest : ∃ N₀ : ℕ, ∀ {r P W V a : ℕ}, 1 ≤ r → 1 ≤ P → P ≤ 2 →
    N₀ ≤ W → 1 ≤ W → V = 0 ∨ V = W → Nonempty (Blocks r P V) → (4 * a) ^ 25 ≤ W ^ 24 →
    ∀ s : State r, Good V s →
    (s.U.card : ℝ) + 260 * r * (W : ℝ) ^ ((1 : ℝ) / 100) ≤ a * (W : ℝ) ^ ((1 : ℝ) / 100) →
    ∃ s' : State r, Good (P * W) s' ∧ Extends s s' ∧
      (s'.U.card : ℝ) ≤ s.U.card + 260 * r * (W : ℝ) ^ ((1 : ℝ) / 100) ∧
      ∀ n, 1 ≤ n → (∀ i, 1 ≤ i → i < n → i ∈ s.U) → n ∈ s'.U := by
  classical
  obtain ⟨N₀, H⟩ := many_squares
  refine ⟨N₀, ?_⟩
  intro r P W V a hr hP hP2 hN₀ hW hV hne ha s hs hcard
  have hroom := budget hW ha
  have hroot := one_le_root hW
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hWle : (W : ℝ) ^ ((97 : ℝ) / 100) ≤ W := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hW : (1 : ℝ) ≤ W)
      (by norm_num : (97 : ℝ) / 100 ≤ 1)
  push_cast at hroom
  -- the smallest unused side `m`
  have hex : ∃ i, 1 ≤ i ∧ i ∉ s.U := by
    by_contra! h
    have := card_le_card (s := Icc 1 (s.U.card + 1)) fun i hi => h i (mem_Icc.mp hi).1
    simp at this
  obtain ⟨m, hm1, hmU, hmin⟩ : ∃ m, 1 ≤ m ∧ m ∉ s.U ∧ ∀ i, 1 ≤ i → i < m → i ∈ s.U :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i h1 h2 =>
      by_contra fun h => Nat.find_min hex h2 ⟨h1, h⟩⟩
  have hmcard : m ≤ s.U.card + 1 := by
    have : Icc 1 (m - 1) ⊆ s.U := fun i hi => by
      have := mem_Icc.mp hi
      exact hmin i this.1 (by omega)
    have := card_le_card this
    rw [Nat.card_Icc] at this
    omega
  have hmW : 4 * m ≤ W := by
    have h1 : (m : ℝ) ≤ s.U.card + 1 := by exact_mod_cast hmcard
    have h2 : (4 * m : ℝ) ≤ W := by nlinarith
    exact_mod_cast h2
  have hblocks : (Fintype.card (Blocks r P V) : ℝ) ≤ 4 * r := by
    have h1 : P ^ 2 ≤ 4 := Nat.pow_le_pow_left hP2 2
    have h2 := (card_blocks r P V).trans (Nat.mul_le_mul_left r h1)
    rw [Nat.mul_comm] at h2
    exact_mod_cast h2
  have hnew : 65 * (Fintype.card (Blocks r P V) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 *
      (W : ℝ) ^ ((1 : ℝ) / 100) ≤ 260 * r * (W : ℝ) ^ ((1 : ℝ) / 100) :=
    mul_le_mul_of_nonneg_right (by rw [Nat.cast_one, one_pow, mul_one]; linarith)
      (by positivity)
  have ha0 : 0 ≤ (a : ℝ) * (W : ℝ) ^ ((1 : ℝ) / 100) := by positivity
  obtain ⟨S, h1, h2, h3, -, h5, h6⟩ := H 1 W W (by simp) le_rfl hN₀ hW
    (κ := Blocks r P V) {m} s.U (by simp)
    (by simpa using ⟨hm1, hmW⟩) (by linarith)
  obtain ⟨s', g1, g2, g3⟩ := place hr hP hW hV s hs S h1 h6 fun b x hx => by
    rcases h3 b x hx with h | h
    · exact mem_singleton.mp h ▸ hmU
    · exact h.1
  refine ⟨s', g1, g2, ?_, ?_⟩
  · have c1 : s'.U.card ≤ s.U.card + ∑ b, (S b).card := by
      rw [g3]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have c2 : (s'.U.card : ℝ) ≤ s.U.card + ∑ b, ((S b).card : ℝ) := by exact_mod_cast c1
    exact c2.trans (by linarith [h5.trans hnew])
  · intro n hn hall
    rw [g3]
    by_cases hnU : n ∈ s.U
    · exact mem_union_left _ hnU
    · have hnm : n = m := by
        rcases lt_trichotomy n m with h | h | h
        · exact absurd (hmin n hn h) hnU
        · exact h
        · exact absurd (hall m hm1 h) hmU
      obtain ⟨b, hb⟩ := h2 m (mem_singleton_self m)
      exact hnm ▸ mem_union_right _ (mem_biUnion.mpr ⟨b, mem_univ _, hb⟩)

/-- The exponential growth of the boards leaves room for the used sides. -/
theorem doubling_room (K j : ℕ) (hK : 1 ≤ K) :
    (K * (j + 2)) ^ 25 ≤ (2 ^ j * (9 * K ^ 2)) ^ 24 := by
  have hj : ∀ j : ℕ, (j + 3) ^ 2 ≤ 9 * 2 ^ j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have h : 2 * (j + 3) ^ 2 = (j + 1 + 3) ^ 2 + (j ^ 2 + 4 * j + 2) := by ring
      rw [pow_succ 2 j]
      linarith [Nat.zero_le (j ^ 2 + 4 * j + 2)]
  calc
    (K * (j + 2)) ^ 25 ≤ (K * (j + 2)) ^ (2 * 24) :=
      Nat.pow_le_pow_right (Nat.mul_pos hK (by omega)) (by norm_num)
    _ = (K ^ 2 * (j + 2) ^ 2) ^ 24 := by rw [pow_mul, mul_pow]
    _ ≤ (K ^ 2 * (9 * 2 ^ j)) ^ 24 := by
      have h : (j + 2) ^ 2 ≤ (j + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h.trans (hj j))) _
    _ = _ := by congr 1; ring

/-- **Theorem 1**, by the doubling proof: one square of each side `1, 2, 3, …` can be
shared out so that `r` quarter-planes are tiled. -/
theorem quarter_planes_by_doubling (r : ℕ) (hr : 1 ≤ r) :
    ∃ (k : ℕ → Fin r) (x y : ℕ → ℕ),
      ∀ c u v, ∃! n, 1 ≤ n ∧ k n = c ∧ Covers (x n) (y n) n u v := by
  obtain ⟨N₀, H⟩ := exists_place_smallest
  -- `M` is large in terms of `r`
  let K : ℕ := 1040 * r + N₀
  let M : ℕ := 9 * K ^ 2
  have hK : 1 ≤ K := by simp only [K]; omega
  have hKM : K ≤ M :=
    (Nat.le_self_pow (by norm_num) K).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  let W (j : ℕ) : ℕ := 2 ^ j * M
  have hMW (j : ℕ) : M ≤ W j := Nat.le_mul_of_pos_left _ (by positivity)
  have hWN (j : ℕ) : N₀ ≤ W j := by have := hMW j; simp only [K] at hKM; omega
  have hW1 (j : ℕ) : 1 ≤ W j := by have := hMW j; omega
  let e (j : ℕ) : ℝ := (W j : ℝ) ^ ((1 : ℝ) / 100)
  have he (j : ℕ) : 0 ≤ e j := by positivity
  have room (j : ℕ) : (4 * (260 * r * (j + 2))) ^ 25 ≤ W j ^ 24 := by
    refine le_trans (Nat.pow_le_pow_left ?_ 25) (doubling_room K j hK)
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by simp only [K]; omega)
  -- after step `j` the boards have side `W j` and the sides `1, …, j + 1` are used
  let I (j : ℕ) (s : State r) : Prop := Good (W j) s ∧
    (s.U.card : ℝ) ≤ 260 * r * (j + 1) * e j ∧ ∀ i, 1 ≤ i → i ≤ j + 1 → i ∈ s.U
  let empty : State r := ⟨∅, fun _ => ⟨0, hr⟩, fun _ => 0, fun _ => 0⟩
  have start : ∃ s, I 0 s := by
    obtain ⟨s, h1, -, h3, h4⟩ := H (P := 1) (W := W 0) (V := 0) (a := 260 * r * (0 + 2)) hr le_rfl
      (by norm_num) (hWN 0) (hW1 0) (Or.inl rfl)
      ⟨⟨⟨0, hr⟩, ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Or.inl rfl⟩⟩⟩ (by simpa using room 0) empty
      ⟨by simp [empty], fun c u v hu => absurd hu (Nat.not_lt_zero u)⟩ (by
        have : 0 ≤ (r : ℝ) * e 0 := by positivity
        change ((∅ : Finset ℕ).card : ℝ) + 260 * r * e 0 ≤ _ * e 0
        push_cast
        simp only [card_empty, Nat.cast_zero]
        linarith)
    refine ⟨s, by simpa using h1, ?_, fun i h h' => h4 i h fun l _ _ => by omega⟩
    change (s.U.card : ℝ) ≤ ((∅ : Finset ℕ).card : ℝ) + 260 * r * e 0 at h3
    simpa using h3
  have step : ∀ j s, I j s → ∃ s', I (j + 1) s' ∧ Extends s s' := by
    rintro j s ⟨hs, hcard, hall⟩
    obtain ⟨s', h1, h2, h3, h4⟩ := H (P := 2) (a := 260 * r * (j + 2)) hr (by norm_num) le_rfl
      (hWN j) (hW1 j) (Or.inr rfl)
      ⟨⟨⟨0, hr⟩, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Or.inr (by simp)⟩⟩⟩ (room j) s hs (by
        change _ + 260 * r * e j ≤ _ * e j
        push_cast
        linarith)
    change (s'.U.card : ℝ) ≤ _ + 260 * r * e j at h3
    have hWW : W (j + 1) = 2 * W j := by simp only [W]; ring
    have hee : e j ≤ e (j + 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : W j ≤ W (j + 1)))
        (by norm_num)
    refine ⟨s', ⟨hWW ▸ h1, ?_, ?_⟩, h2⟩
    · have h5 : 260 * (r : ℝ) * (j + 2) * e j ≤ 260 * r * (j + 2) * e (j + 1) :=
        mul_le_mul_of_nonneg_left hee (by positivity)
      push_cast
      linarith
    · intro i hi hij
      by_cases h : i ≤ j + 1
      · exact h2.1 (hall i hi h)
      · exact h4 i hi fun l hl hli => hall l hl (by omega)
  obtain ⟨s₀, h₀⟩ := start
  obtain ⟨f, hf⟩ := exists_seq I Extends s₀ h₀ step
  obtain ⟨k, x, y, h, -⟩ := limit W
    (fun j => Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (hK.trans hKM))) f
    (fun j => (hf j).1.1) (fun j => (hf j).2)
    (fun n hn => ⟨n, (hf n).1.2.2 n hn (by omega)⟩)
  exact ⟨k, x, y, h⟩

end SquareTilings
