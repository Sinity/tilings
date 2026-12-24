module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev

/-!
# Tilings of the plane by equilateral triangles: the verified statements

The plane is `ℂ`. Triangles are given by their three corners, and `equilateral` says that they are
equilateral with side `n`. A family of triangles tiles the plane if it covers the plane and the
interiors of any two of its triangles are disjoint.
In `squares_with_missing_sides` a square is given by the unit cells in it.

This file uses Mathlib only. `Check/Triangles.lean` repeats the statements and proves them.
Comparator requires the terms in both files to be identical. With all of Mathlib imported Lean
finds other instances, so this file imports the parts of Mathlib that the proofs use.
-/

@[expose] public section

namespace TrianglesCheck
open Set

/-- The third corner of the equilateral triangle on `0` and `1`. -/
noncomputable def ω : ℂ := ⟨1 / 2, √3 / 2⟩

/-- The triangle with corners `p`, `p + n`, `p + n ω`. It points up. -/
noncomputable def up (p : ℂ) (n : ℕ) : Set ℂ := convexHull ℝ {p, p + n, p + n * ω}

/-- The triangle with corners `q`, `q - n`, `q - n ω`. It points down. -/
noncomputable def down (q : ℂ) (n : ℕ) : Set ℂ := convexHull ℝ {q, q - n, q - n * ω}

/-- These triangles are equilateral with side `n`. -/
theorem equilateral (p q : ℂ) (n : ℕ) :
    (dist p (p + n) = n ∧ dist p (p + n * ω) = n ∧ dist (p + n) (p + n * ω) = n) ∧
    (dist q (q - n) = n ∧ dist q (q - n * ω) = n ∧ dist (q - n) (q - n * ω) = n) := by
  sorry

/-- **Every side exactly twice.** One triangle of each side `n ≥ 1` that points up and one that
points down cover the plane, and the interiors of any two of them are disjoint. -/
theorem every_side_twice : ∃ p q : ℕ → ℂ,
    (⋃ n ∈ {n : ℕ | 1 ≤ n}, (up (p n) n ∪ down (q n) n)) = univ ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≠ n →
      Disjoint (interior (up (p m) m)) (interior (up (p n) n)) ∧
      Disjoint (interior (down (q m) m)) (interior (down (q n) n))) ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Disjoint (interior (up (p m) m)) (interior (down (q n) n)) := by
  sorry

/-- **Infinitely many sides once.** For an infinite set `O` of sides: one triangle of each side `n ≥
1` that points up, and one of each side `n ≥ 1` outside `O` that points down, cover the plane, and
the interiors of any two of them are disjoint. -/
theorem infinitely_many_sides_once : ∃ (O : Set ℕ) (p q : ℕ → ℂ), O.Infinite ∧ (∀ n ∈ O, 1 ≤ n) ∧
    (⋃ n ∈ {n : ℕ | 1 ≤ n}, up (p n) n) ∪ (⋃ n ∈ {n : ℕ | 1 ≤ n} \ O, down (q n) n) = univ ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≠ n → Disjoint (interior (up (p m) m)) (interior (up (p n) n))) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ∉ O → n ∉ O → m ≠ n →
      Disjoint (interior (down (q m) m)) (interior (down (q n) n))) ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → n ∉ O →
      Disjoint (interior (up (p m) m)) (interior (down (q n) n)) := by
  sorry

/-- **Any one side once.** One triangle of each side `n ≥ 1` that points up, and one of each side
except `m` that points down, cover the plane, and the interiors of any two of them are disjoint. So
the side `m` occurs once and every other side twice. -/
theorem any_side_once (m : ℕ) (hm : 1 ≤ m) : ∃ p q : ℕ → ℂ,
    (⋃ n ∈ {n : ℕ | 1 ≤ n}, up (p n) n) ∪ (⋃ n ∈ {n : ℕ | 1 ≤ n ∧ n ≠ m}, down (q n) n) = univ ∧
    (∀ k n : ℕ, 1 ≤ k → 1 ≤ n → k ≠ n →
      Disjoint (interior (up (p k) k)) (interior (up (p n) n))) ∧
    (∀ k n : ℕ, 1 ≤ k → 1 ≤ n → k ≠ m → n ≠ m → k ≠ n →
      Disjoint (interior (down (q k) k)) (interior (down (q n) n))) ∧
    ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n ≠ m →
      Disjoint (interior (up (p k) k)) (interior (down (q n) n)) := by
  sorry

open scoped Classical in
/-- **Positive upper density.** One triangle of each side in `U` that points up and one of each side
in `D` that points down cover the plane, and the interiors of any two of them are disjoint. Every
side `n ≥ 1` lies in `U` or in `D`, so it occurs once or twice. For infinitely many `N`, at least
`N / 69` of the sides `1, …, N` occur once. -/
theorem positive_upper_density : ∃ (U D : Set ℕ) (p q : ℕ → ℂ), U ∪ D = {n | 1 ≤ n} ∧
    (⋃ n ∈ U, up (p n) n) ∪ (⋃ n ∈ D, down (q n) n) = univ ∧
    (∀ m ∈ U, ∀ n ∈ U, m ≠ n → Disjoint (interior (up (p m) m)) (interior (up (p n) n))) ∧
    (∀ m ∈ D, ∀ n ∈ D, m ≠ n → Disjoint (interior (down (q m) m)) (interior (down (q n) n))) ∧
    (∀ m ∈ U, ∀ n ∈ D, Disjoint (interior (up (p m) m)) (interior (down (q n) n))) ∧
    ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (N : ℝ) / 69 ≤ ((Finset.Icc 1 N).filter fun n => ¬(n ∈ U ∧ n ∈ D)).card := by
  sorry

open scoped Classical in
/-- **Squares with some sides missing.** Suppose that for infinitely many `N` at most `N ^ (97 /
100) / 2` of the numbers `1, …, N` lie in `Z`. Then one square of each side `n ≥ 1` outside `Z`
tiles the plane: every unit cell `(u, v)` lies in exactly one of them. -/
theorem squares_with_missing_sides (Z : Set ℕ) (few : ∀ N₁ : ℕ, ∃ N ≥ N₁,
      (((Finset.Icc 1 N).filter fun n => n ∈ Z).card : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) / 2) :
    ∃ x y : ℕ → ℤ, ∀ u v : ℤ, ∃! n : ℕ, (1 ≤ n ∧ n ∉ Z) ∧
      (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n) := by
  sorry

end TrianglesCheck
