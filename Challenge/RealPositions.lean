module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Instances.Real.Lemmas

/-! The statements of `Check/RealPositions.lean` without proofs, for Comparator. -/

@[expose] public section

namespace MoreTilingsCheck

/-- The region has finitely many edges, all on the lines `x = -B, …, B` and `y = -B, …, B`:
whether a cell belongs to it only depends on its coordinates cut to `[-B, B]`. -/
def FinitelyManyEdges (R : ℤ → ℤ → Prop) : Prop :=
  ∃ B : ℕ, ∀ u v, R u v ↔ R (max (-B) (min u B)) (max (-B) (min v B))

/-- From some height or column on, the region has a separate strip `a ≤ · < b`: its cells
belong to the region, the cells next to it on both sides do not. The four cases are the
directions up, down, right and left. -/
def HasHalfStripEnd (R : ℤ → ℤ → Prop) : Prop :=
  ∃ a b h : ℤ, a < b ∧
    ((∀ v ≥ h, ¬ R (a - 1) v ∧ ¬ R b v ∧ ∀ u, a ≤ u → u < b → R u v) ∨
     (∀ v ≤ h, ¬ R (a - 1) v ∧ ¬ R b v ∧ ∀ u, a ≤ u → u < b → R u v) ∨
     (∀ u ≥ h, ¬ R u (a - 1) ∧ ¬ R u b ∧ ∀ v, a ≤ v → v < b → R u v) ∨
     (∀ u ≤ h, ¬ R u (a - 1) ∧ ¬ R u b ∧ ∀ v, a ≤ v → v < b → R u v))

end MoreTilingsCheck

namespace RealCheck

open Set MoreTilingsCheck

/-- The closed square of side `n` with lower left corner `(x n, y n)`. -/
def square (x y : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) := Icc (x n) (x n + n) ×ˢ Icc (y n) (y n + n)

/-- The union of the closed unit cells with lower left corner `(u, v)`, where `R u v` holds. -/
def region (R : ℤ → ℤ → Prop) : Set (ℝ × ℝ) :=
  {p | ∃ u v : ℤ, R u v ∧ p ∈ Icc (u : ℝ) (u + 1) ×ˢ Icc (v : ℝ) (v + 1)}

/-- One closed square of each side in `S` tiles the set `A`: together they are `A`, and their
interiors are disjoint. All sides are positive. -/
def SquaresTile (A : Set (ℝ × ℝ)) (S : Set ℕ) : Prop :=
  0 ∉ S ∧ ∃ x y : ℕ → ℝ, ⋃ n ∈ S, square x y n = A ∧
    ∀ m ∈ S, ∀ n ∈ S, m ≠ n → Disjoint (interior (square x y m)) (interior (square x y n))

/-- The set `A` enlarged by the factor `c`. -/
def enlarge (c : ℕ) (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ q ∈ A, p = ((c : ℝ) * q.1, (c : ℝ) * q.2)}

/-- **Theorem 5 of the paper** (Theorem D). For an infinite region with finitely many edges are
equivalent: no end is a half-strip; every large scaled copy can be tiled by one square of each side
`1, 2, 3, …`; some scaled copy can be tiled by squares whose sides are different positive integers.
The squares may have any real positions. -/
theorem theorem_D_real (R : ℤ → ℤ → Prop) (hR : FinitelyManyEdges R)
    (hinf : {p : ℤ × ℤ | R p.1 p.2}.Infinite) :
    List.TFAE [
      ¬ HasHalfStripEnd R,
      ∃ C : ℕ, ∀ c : ℕ, C ≤ c → SquaresTile (enlarge c (region R)) {n | 1 ≤ n},
      ∃ (c : ℕ) (S : Set ℕ), 1 ≤ c ∧ SquaresTile (enlarge c (region R)) S] := by
  sorry

/-- **Theorem 4 of the paper, lower bound.** If squares of sides `1, …, n` without overlap lie in a
`w × l` rectangle, for example in a tiling of the plane, its perimeter is at least `2 n ^ (3 / 2)`.
All positions and the sides of the rectangle are real numbers. -/
theorem theorem_4_lower_bound_real (x y : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i ≠ j →
      Disjoint (interior (square x y i)) (interior (square x y j)))
    (a b w l : ℝ) (hin : ∀ i ∈ Icc 1 n, square x y i ⊆ Icc a (a + w) ×ˢ Icc b (b + l)) :
    2 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * (w + l) := by
  sorry

end RealCheck
