module

public import Mathlib

/-! The statement of the doubling proof in `SquareTilings/Doubling.lean`, for Comparator. -/

@[expose] public section

namespace SquareTilings

def Covers (x y s u v : ℕ) : Prop := x ≤ u ∧ u < x + s ∧ y ≤ v ∧ v < y + s

/-- **Theorem 1**, by the doubling proof: one square of each side `1, 2, 3, …` can be
shared out so that `r` quarter-planes are tiled. -/
theorem quarter_planes_by_doubling (r : ℕ) (hr : 1 ≤ r) :
    ∃ (k : ℕ → Fin r) (x y : ℕ → ℕ),
      ∀ c u v, ∃! n, 1 ≤ n ∧ k n = c ∧ Covers (x n) (y n) n u v := by
  sorry

end SquareTilings
