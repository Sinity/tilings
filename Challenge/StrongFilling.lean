module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The statements of `Check/StrongFilling.lean` without proofs, for Comparator. -/

@[expose] public section

namespace StrongCheck

open Finset Real

/-- The rectangle `[0, w] × [0, h]` is tiled by one square of each side in `S`. -/
def Tiles (w h : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x y : ℕ → ℕ, (∀ n ∈ S, 1 ≤ n ∧ x n + n ≤ w ∧ y n + n ≤ h) ∧
    ∀ u v, u < w → v < h → ∃! n, n ∈ S ∧ x n ≤ u ∧ u < x n + n ∧ y n ≤ v ∧ v < y n + n

/-- **Lemma 2 (filling, strong form).** -/
theorem lemma_2 : ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ N ≥ N₀, ∀ {ι : Type} [Fintype ι]
    (w h : ι → ℕ) (X : Finset ℕ),
    (∀ i, N ≤ 4 * w i ∧ w i ≤ 4 * N ∧ N ≤ 4 * h i ∧ h i ≤ 4 * N) →
    #X + C * Fintype.card ι * log N ^ 8 ≤ N / (C * log N ^ 13) →
    ∃ S : ι → Finset ℕ, (∀ i, Tiles (w i) (h i) (S i)) ∧
      (∀ i, ∀ x ∈ S i, x ∉ X ∧ N / (C * log N ^ 4) ≤ x ∧ 2 * x ≤ N) ∧
      (∀ i, (#(S i) : ℝ) ≤ C * log N ^ 8) ∧
      (∀ i j x, x ∈ S i → x ∈ S j → i = j) := by
  sorry

/-- **Lemma 3 (one rectangle).** The shorter side is `N`. -/
theorem lemma_3 : ∃ (N₁ : ℕ) (A A' c : ℝ), 0 < A ∧ 0 < A' ∧ 0 < c ∧ ∀ N ≥ N₁, ∀ U V : ℕ,
    N ≤ U → N ≤ V → (U = N ∨ V = N) → (U : ℝ) ≤ (3 + 1 / log N) * N →
    (V : ℝ) ≤ (3 + 1 / log N) * N → ∀ X : Finset ℕ, #X * (A * log N ^ 13) ≤ N →
    ∃ S, Tiles U V S ∧ (∀ x ∈ S, x ∉ X ∧ c * N ≤ x * log N ^ 4 ∧ 8 * x ≤ N) ∧
      (#S : ℝ) ≤ A' * log N ^ 8 := by
  sorry

/-- **Theorem 3.** Any set `F` of sides up to `n` is the exact set of small tiles of a tiling of
the square of side `L`, for every `L ≥ C n^(3/2) (log 2n)^21`. -/
theorem theorem_3 : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ F ⊆ Icc 1 n, ∀ L : ℕ,
    C * ((n : ℝ) ^ ((3 : ℝ) / 2) * log (2 * n) ^ 21) ≤ L →
    ∃ S : Finset ℕ, Tiles L L S ∧ 1 < #S ∧ S.filter (· ≤ n) = F := by
  sorry

/-- **Theorem 4.** A tiling of the plane by one square of each side `1, 2, 3, …` such that
* the squares `1, …, n` lie in a square of side at most `C n^(3/2) (log 2n)^21`;
* the squares can be laid in an order `σ 0, σ 1, …` in which each square after the first shares a
  segment of positive length with an earlier one, and at every moment every laid side is at most
  `C s (log 2s)^21` for every side `s` not yet laid. -/
theorem theorem_4 : ∃ x y : ℕ → ℤ,
    (∀ u v : ℤ, ∃! n : ℕ, 1 ≤ n ∧ (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ (a b : ℤ) (W : ℕ),
      (W : ℝ) ≤ C * ((n : ℝ) ^ ((3 : ℝ) / 2) * log (2 * n) ^ 21) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n → a ≤ x i ∧ x i + i ≤ a + W ∧ b ≤ y i ∧ y i + i ≤ b + W) ∧
    ∃ σ : ℕ → ℕ, (∀ i, 1 ≤ σ i) ∧ Function.Injective σ ∧ (∀ n, 1 ≤ n → ∃ i, σ i = n) ∧
      (∀ i, 1 ≤ i → ∃ i' < i,
        ((x (σ i) + σ i = x (σ i') ∨ x (σ i') + σ i' = x (σ i)) ∧
          max (y (σ i)) (y (σ i')) < min (y (σ i) + σ i) (y (σ i') + σ i')) ∨
        ((y (σ i) + σ i = y (σ i') ∨ y (σ i') + σ i' = y (σ i)) ∧
          max (x (σ i)) (x (σ i')) < min (x (σ i) + σ i) (x (σ i') + σ i'))) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i s : ℕ, 1 ≤ s → (∀ i' ≤ i, σ i' ≠ s) →
        ∀ i' ≤ i, (σ i' : ℝ) ≤ C * (s * log (2 * s) ^ 21) := by
  sorry

end StrongCheck
