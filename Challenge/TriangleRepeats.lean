module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card

/-!
# Finitely many repeats: the verified statements

Theorem 7 of "Every triangle twice": let the plane be tiled by equilateral triangles with integer
sides, and let each side be used at most `M` times. If only finitely many pairs of triangles share a
side, then the sides that occur have density zero (`density_zero`). So if every side `1, 2, 3, …`
occurs, then infinitely many pairs of triangles share a side (`infinitely_many_shared_sides`), and
infinitely many sides are repeated (`infinitely_many_repeated_sides`).

The plane is `ℂ`. This file uses Mathlib only. `Check/TriangleRepeats.lean` repeats the statements and
proves them, with the triangles from `Triangles/Basic.lean`.
-/

@[expose] public section

namespace Triangles
open Set

/-- The point `1/2 + (√3/2) i`, a vertex of the equilateral triangle on `0`, `1`. -/
noncomputable def ω : ℂ := ⟨1 / 2, √3 / 2⟩

/-- The closed equilateral triangle of side `n` that points up, with lower left corner `p`. -/
noncomputable def up (p : ℂ) (n : ℕ) : Set ℂ := convexHull ℝ {p, p + n, p + n * ω}

/-- The closed equilateral triangle of side `n` that points down, with upper right corner `q`. -/
noncomputable def down (q : ℂ) (n : ℕ) : Set ℂ := convexHull ℝ {q, q - n, q - n * ω}

end Triangles

namespace RepeatsCheck
open Set

/-- The closed triangle of side `n` at `p`, pointing up or down. -/
noncomputable def tri (b : Bool) (p : ℂ) (n : ℕ) : Set ℂ :=
  if b then Triangles.up p n else Triangles.down p n

/-- Its corners: `p`, `p + n`, `p + n ω` if it points up and `p`, `p - n`, `p - n ω` if it points
down. -/
noncomputable def corners (b : Bool) (p : ℂ) (n : ℕ) : Set ℂ :=
  if b then {p, p + n, p + n * Triangles.ω} else {p, p - n, p - n * Triangles.ω}

/-- A set of positive integers of density zero. -/
def DensityZero (S : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ((S ∩ Icc 1 N).ncard : ℝ) ≤ ε * N

variable {ι : Type*} (isUp : ι → Bool) (pos : ι → ℂ) (side : ι → ℕ)

/-- The triangles `i` and `j` have two corners in common, that is, they share a side. -/
def Shares (i j : ι) : Prop :=
  i ≠ j ∧ ∃ z w, z ≠ w ∧ z ∈ corners (isUp i) (pos i) (side i) ∧
    w ∈ corners (isUp i) (pos i) (side i) ∧ z ∈ corners (isUp j) (pos j) (side j) ∧
    w ∈ corners (isUp j) (pos j) (side j)

/-- The triangles have positive sides, cover the plane and have disjoint interiors. -/
def IsTiling : Prop :=
  (∀ i, 1 ≤ side i) ∧ (⋃ i, tri (isUp i) (pos i) (side i)) = univ ∧
    ∀ i j, i ≠ j → Disjoint (interior (tri (isUp i) (pos i) (side i)))
      (interior (tri (isUp j) (pos j) (side j)))

variable {isUp pos side}

/-- **Theorem 7 (a).** If every side is used at most `M` times and finitely many pairs of triangles
share a side, then the sides that occur have density zero. -/
theorem density_zero {M : ℕ} (h : IsTiling isUp pos side)
    (bound : ∀ n, {i | side i = n}.encard ≤ M)
    (few : {q : ι × ι | Shares isUp pos side q.1 q.2}.Finite) :
    DensityZero {n | ∃ i, side i = n} := by
  sorry

/-- **Theorem 7 (b).** If every side is used at most `M` times and every side `1, 2, 3, …` occurs,
then infinitely many pairs of triangles share a side. -/
theorem infinitely_many_shared_sides {M : ℕ} (h : IsTiling isUp pos side)
    (bound : ∀ n, {i | side i = n}.encard ≤ M) (all : ∀ n, 1 ≤ n → ∃ i, side i = n) :
    {q : ι × ι | Shares isUp pos side q.1 q.2}.Infinite := by
  sorry

/-- **Theorem 7 (b), the last sentence.** Then infinitely many sides are repeated, that is, used by
more than one triangle. -/
theorem infinitely_many_repeated_sides {M : ℕ} (h : IsTiling isUp pos side)
    (bound : ∀ n, {i | side i = n}.encard ≤ M) (all : ∀ n, 1 ≤ n → ∃ i, side i = n) :
    {n | ∃ i j, i ≠ j ∧ side i = n ∧ side j = n}.Infinite := by
  sorry

end RepeatsCheck
