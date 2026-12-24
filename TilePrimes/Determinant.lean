module

public import TileGcd.Nonmultiples
import Mathlib.Tactic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Determinants of two blocks of difference rows

The columns of a square integer matrix are split into two blocks, and in each block every row is
a difference of two unit vectors, either of which may be missing. Then the determinant is at most
a binomial coefficient (`abs_det_le_choose`): split every row into its two parts; for each choice
of parts the determinant is `0`, `1` or `-1` by `det_diff`, and it is `0` unless each block gets
as many rows as it has columns.
-/

namespace TileGcd.Repeated
open Finset Matrix

variable {p q : Type*} [DecidableEq p] [DecidableEq q]

lemma IsDiff.inl {r : p → ℤ} (h : IsDiff r) : IsDiff (Sum.elim r (0 : q → ℤ)) := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨a.map Sum.inl, b.map Sum.inl, ?_⟩
  rintro (j | j) <;> simp [h]

lemma IsDiff.inr {r : q → ℤ} (h : IsDiff r) : IsDiff (Sum.elim (0 : p → ℤ) r) := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨a.map Sum.inr, b.map Sum.inr, ?_⟩
  rintro (j | j) <;> simp [h]

variable [Fintype p] [Fintype q]

/-- If the rows in `T` are zero on the second block of columns, the other rows are zero on the
first block, and `T` does not have as many rows as the first block has columns, then the
determinant is zero. -/
lemma det_eq_zero_of_blocks (M : Matrix (p ⊕ q) (p ⊕ q) ℤ) (T : Finset (p ⊕ q))
    (h1 : ∀ i ∈ T, ∀ j, M i (.inr j) = 0) (h2 : ∀ i ∉ T, ∀ j, M i (.inl j) = 0)
    (hT : T.card ≠ Fintype.card p) : M.det = 0 := by
  rw [det_apply']
  refine sum_eq_zero fun σ _ => ?_
  by_contra hne
  have h0 : ∀ j, M (σ j) j ≠ 0 := fun j =>
    prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) j (mem_univ j)
  refine hT (Eq.symm ?_)
  rw [← card_univ]
  refine card_bij (fun j _ => σ (.inl j)) (fun j _ => ?_) (fun a _ b _ e => ?_) fun i hi => ?_
  · by_contra hj
    exact h0 (.inl j) (h2 _ hj j)
  · exact Sum.inl_injective (σ.injective e)
  · rcases hj : σ.symm i with j | j
    · exact ⟨j, mem_univ j, by rw [← hj, σ.apply_symm_apply]⟩
    · refine absurd (h1 i hi j) ?_
      have := h0 (.inr j)
      rwa [← hj, σ.apply_symm_apply, hj] at this

/-- If every row is a difference row in each of the two blocks of columns, the determinant is at
most the number of ways to choose the rows of the first block. -/
theorem abs_det_le_choose (M : Matrix (p ⊕ q) (p ⊕ q) ℤ)
    (h1 : ∀ i, IsDiff fun j => M i (.inl j)) (h2 : ∀ i, IsDiff fun j => M i (.inr j)) :
    |M.det| ≤ (Fintype.card (p ⊕ q)).choose (Fintype.card p) := by
  let L (i : p ⊕ q) : p ⊕ q → ℤ := Sum.elim (fun j => M i (.inl j)) 0
  let R (i : p ⊕ q) : p ⊕ q → ℤ := Sum.elim 0 fun j => M i (.inr j)
  have hM : M = L + R := by
    funext i j
    rcases j with j | j <;> simp [L, R]
  have hdet : M.det = ∑ T : Finset (p ⊕ q), det (T.piecewise L R) := by
    rw [hM]
    exact (detRowAlternating (R := ℤ) (n := p ⊕ q)).toMultilinearMap.map_add_univ L R
  have hterm (T : Finset (p ⊕ q)) :
      |det (T.piecewise L R)| ≤ if T.card = Fintype.card p then 1 else 0 := by
    split_ifs with hT
    · refine sq_le_one_iff_abs_le_one _ |>.mp (det_diff _ fun i => ?_)
      by_cases hi : i ∈ T
      · rw [piecewise_eq_of_mem _ _ _ hi]
        exact (h1 i).inl
      · rw [piecewise_eq_of_notMem _ _ _ hi]
        exact (h2 i).inr
    · refine (abs_eq_zero.mpr
        (det_eq_zero_of_blocks _ T (fun i hi j => ?_) (fun i hi j => ?_) hT)).le
      · rw [piecewise_eq_of_mem _ _ _ hi]
        rfl
      · rw [piecewise_eq_of_notMem _ _ _ hi]
        rfl
  calc |M.det| ≤ ∑ T : Finset (p ⊕ q), |det (T.piecewise L R)| := by
        rw [hdet]
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ T : Finset (p ⊕ q), if T.card = Fintype.card p then 1 else 0 :=
        sum_le_sum fun T _ => hterm T
    _ = _ := by rw [sum_boole, univ_filter_card_eq, card_powersetCard, card_univ]

/-- An integer matrix with independent columns has a square submatrix, with all columns, whose
determinant is not zero. -/
theorem exists_det_ne_zero {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : Matrix ι n ℤ) (hA : ∀ w : n → ℝ, A.map (Int.castRingHom ℝ) *ᵥ w = 0 → w = 0) :
    ∃ f : n → ι, Function.Injective f ∧ (A.submatrix f id).det ≠ 0 := by
  let B := A.map (Int.castRingHom ℝ)
  have h1 : (Bᴴ * B).PosDef := PosDef.conjTranspose_mul_self _
    ((injective_iff_map_eq_zero B.mulVecLin).mpr hA)
  have h2 : Bᴴ * B = (Int.castRingHom ℝ).mapMatrix (Aᵀ * A) := by
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, conjTranspose_eq_transpose_of_trivial]
    rfl
  have h3 : (Aᵀ * A).det ≠ 0 := fun h => by
    have := h1.det_pos
    rw [h2, ← RingHom.map_det, h, map_zero] at this
    exact this.false
  obtain ⟨f, hf⟩ : ∃ f : n → ι, (A.submatrix f id).det ≠ 0 := by
    by_contra! h0
    have := cauchy_binet A
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      mul_eq_zero, Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or] at this
    exact h3 this
  refine ⟨f, fun i j hij => ?_, hf⟩
  by_contra ne
  exact hf (det_zero_of_row_eq ne (by funext l; simp [hij]))

end TileGcd.Repeated
