module

public import SquareTilings.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Area bounds

A square tiled by different squares that include those of sides `1, …, n` has side
more than `n^(3/2) / √3`. So the exponent `37/24` in Theorem 3 cannot be replaced by
a number below `3/2`.
-/

@[expose] public section

namespace SquareTilings
open Finset

theorem cube_lt_sum_sq {n : ℕ} (hn : 1 ≤ n) : n ^ 3 < 3 * ∑ i ∈ Icc 1 n, i ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have h : n ^ 3 + 3 * (n + 1) ^ 2 = (n + 1) ^ 3 + (3 * n + 2) := by ring
    rw [sum_Icc_succ_top (by omega), Nat.mul_add]
    omega

/-- The areas of the tiles add up to at most the area of the rectangle. -/
theorem TilesRect.area_le {w h : ℕ} {S : Finset ℕ} (H : TilesRect w h S) :
    ∑ i ∈ S, i ^ 2 ≤ w * h := by
  classical
  obtain ⟨x, y, hin, hcov⟩ := H
  let Q (i : ℕ) : Finset (ℕ × ℕ) := Ico (x i) (x i + i) ×ˢ Ico (y i) (y i + i)
  have memQ (i : ℕ) (p : ℕ × ℕ) : p ∈ Q i ↔ Covers (x i) (y i) i p.1 p.2 := by
    simp [Q, Covers, and_assoc]
  have hsub (i : ℕ) (hi : i ∈ S) (p : ℕ × ℕ) (hp : p ∈ Q i) : p.1 < w ∧ p.2 < h := by
    have h1 := hin i hi
    have h2 := (memQ i p).1 hp
    unfold Covers at h2
    omega
  have hdis : (S : Set ℕ).PairwiseDisjoint Q := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun p hp hp' => hij ?_
    have h1 := hsub i hi p hp
    exact (hcov p.1 p.2 h1.1 h1.2).unique ⟨hi, (memQ i p).1 hp⟩ ⟨hj, (memQ j p).1 hp'⟩
  have h1 : S.biUnion Q ⊆ range w ×ˢ range h := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
    simpa using hsub i hi p hpi
  have h2 := card_le_card h1
  rw [card_biUnion hdis] at h2
  simpa [Q, sq] using h2

/-- If the sides `1, …, n` all occur, the outer side `L` satisfies `L² > n³ / 3`. -/
theorem cube_lt_of_tiles {n L : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (H : TilesRect L L S)
    (hS : Icc 1 n ⊆ S) : n ^ 3 < 3 * L ^ 2 := by
  have h1 := cube_lt_sum_sq hn
  have h2 := (sum_le_sum_of_subset hS).trans H.area_le
  rw [← sq] at h2
  omega

/-- No exponent below `3/2` works in Theorem 3, even for `F = {1, …, n}`. -/
theorem exponent_lower {C e : ℝ} (H : ∀ n : ℕ, 1 ≤ n → ∃ (L : ℕ) (S : Finset ℕ),
    (L : ℝ) ≤ C * (n : ℝ) ^ e ∧ TilesRect L L S ∧ Icc 1 n ⊆ S) : 3 / 2 ≤ e := by
  by_contra! he
  have key (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ (3 - 2 * e) < 3 * C ^ 2 := by
    obtain ⟨L, S, hL, hT, hS⟩ := H n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (n : ℝ) ^ 3 < 3 * (L : ℝ) ^ 2 := by exact_mod_cast cube_lt_of_tiles hn hT hS
    have h2 : (L : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ e) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg L) hL 2
    have h3 : ((n : ℝ) ^ e) ^ 2 = (n : ℝ) ^ (2 * e) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, mul_comm]
      norm_num
    have h4 : (n : ℝ) ^ (3 - 2 * e) * (n : ℝ) ^ (2 * e) = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_add hn0, sub_add_cancel]
      exact_mod_cast Real.rpow_natCast (n : ℝ) 3
    rw [mul_pow, h3] at h2
    refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hn0 (2 * e)).le
    rw [h4]
    linarith
  have h := ((tendsto_rpow_atTop (show 0 < 3 - 2 * e by linarith)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 * C ^ 2)
  obtain ⟨n, h1, h2⟩ := (h.and (Filter.eventually_ge_atTop 1)).exists
  exact absurd h1 (not_le.mpr (key n h2))

end SquareTilings
