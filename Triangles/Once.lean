module

public import Triangles.Grid

/-!
# Infinitely many sides once

The tiling of the triangular grid from `Triangles.Grid`, as a tiling of the plane.
-/

@[expose] public section

namespace Triangles

/-- **Theorem.** The plane can be tiled by equilateral triangles with sides `1, 2, 3, …` so that
infinitely many sides, those in `O`, occur exactly once and all others exactly twice. -/
theorem exists_onceTwiceTiling : ∃ (O : Set ℕ) (p q : ℕ → ℂ), O.Infinite ∧ (∀ n ∈ O, 1 ≤ n) ∧
    Tiling {n | 1 ≤ n} ({n | 1 ≤ n} \ O) p q := by
  obtain ⟨O, p, q, hO, hO₁, h⟩ := exists_grid_tiling
  refine ⟨O, _, _, hO, hO₁, Tiling.of_grid (p := p) (q := q) (fun _ h => h) (fun _ h => h.1)
    fun e i j he => (existsUnique_congr fun t => ?_).1 (h e i j he)⟩
  obtain ⟨d, n⟩ := t
  cases d <;> simp [and_assoc]

end Triangles
