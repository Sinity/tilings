module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tilings of the plane by different squares

Definitions for the statement: tilings of the plane by squares with sides parallel to the axes and
different positive integer sides, at arbitrary real positions, and connectedness
of the squares `1, …, n`.

All squares are parallel to the axes by definition. Nothing is claimed about tilted squares.
-/

@[expose] public section

namespace ConnectedSquares
open Set

/-- The closed square of side `n` with lower left corner `(x n, y n)`. -/
def square (x y : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) := Icc (x n) (x n + n) ×ˢ Icc (y n) (y n + n)

/-- One square of each side `n ∈ S`, at `(x n, y n)`, tile the plane: the closed squares cover it
and their interiors are disjoint. Since squares are named by their sides, no side occurs twice. -/
structure IsTiling (S : Set ℕ) (x y : ℕ → ℝ) : Prop where
  pos : ∀ n ∈ S, 0 < n
  cover : ⋃ n ∈ S, square x y n = univ
  disjoint : S.PairwiseDisjoint fun n => interior (square x y n)

/-- The closed squares of sides `a` and `b` have a common point; a common corner is enough. -/
def Touch (x y : ℕ → ℝ) (a b : ℕ) : Prop := (square x y a ∩ square x y b).Nonempty

/-- The closed squares of sides `a` and `b` have a common segment of positive length. -/
def ShareSegment (x y : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∃ p q : ℝ × ℝ, p ≠ q ∧ segment ℝ p q ⊆ square x y a ∩ square x y b

/-- The squares `1, …, n` are connected by the contact relation `r`: any two of them are joined by a
chain of squares from `1, …, n` in which consecutive squares are in relation `r`. -/
def ConnectedBy (r : ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
    Relation.ReflTransGen (fun a b => a ∈ Icc 1 n ∧ b ∈ Icc 1 n ∧ r a b) i j

end ConnectedSquares
