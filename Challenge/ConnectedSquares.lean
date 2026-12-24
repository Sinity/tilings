module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Connected prefixes: the verified statements

The statements of `Check/ConnectedSquares.lean` without proofs, for Comparator.
In `ConnectedPrefixes` all squares have sides parallel to the axes; in `TiltedPrefixes` they may be
turned by any angles.
Squares are named by their sides, so no side occurs twice. Positions are real numbers.
-/

@[expose] public section

namespace ConnectedPrefixes
open Set

/-- The closed square of side `n` with lower left corner `(x n, y n)`. -/
def square (x y : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) := Icc (x n) (x n + n) ×ˢ Icc (y n) (y n + n)

/-- One square of each side `n ∈ S` tile the plane: the closed squares cover it, and their
interiors are disjoint. -/
def Tiles (S : Set ℕ) (x y : ℕ → ℝ) : Prop :=
  (∀ n ∈ S, 0 < n) ∧ ⋃ n ∈ S, square x y n = univ ∧
    ∀ m ∈ S, ∀ n ∈ S, m ≠ n → Disjoint (interior (square x y m)) (interior (square x y n))

/-- Any two of the squares `1, …, n` are joined by a chain of squares from `1, …, n` in which
consecutive squares are in relation `r`. -/
def Connected (r : ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
    Relation.ReflTransGen (fun a b => a ∈ Icc 1 n ∧ b ∈ Icc 1 n ∧ r a b) i j

variable {S : Set ℕ} {x y : ℕ → ℝ}

/-- **Main theorem.** If the sides `1, …, 19` occur in a tiling of the plane by different squares,
then the squares `1, …, n` are disconnected for some `n ≤ 19`. Here two squares are in contact if
they have a common point; a common corner is enough. -/
theorem not_connected (h : Tiles S x y) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬Connected (fun a b => (square x y a ∩ square x y b).Nonempty) n := by
  sorry

/-- The same if contact means a common segment of positive length. -/
theorem not_connected_by_segments (h : Tiles S x y) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬Connected
      (fun a b => ∃ p q : ℝ × ℝ, p ≠ q ∧ segment ℝ p q ⊆ square x y a ∩ square x y b) n := by
  sorry

/-- The same in terms of topology: for some `n ≤ 19` the union of the closed squares `1, …, n` is
not a connected set. -/
theorem union_not_connected (h : Tiles S x y) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬IsConnected (⋃ i ∈ Icc 1 n, square x y i) := by
  sorry

/-- **Eighteen squares stay together.** There is a tiling of the plane with exactly one square of
each side `1, 2, 3, …` in which, for every `n ≤ 18`, the squares `1, …, n` are connected along
segments of positive length. All corners have integer coordinates. -/
theorem eighteen_connected : ∃ x y : ℕ → ℤ,
    Tiles {n | 1 ≤ n} (fun n ↦ x n) (fun n ↦ y n) ∧
    ∀ n ≤ 18, Connected (fun a b ↦ ∃ p q : ℝ × ℝ, p ≠ q ∧ segment ℝ p q ⊆
      square (fun n ↦ x n) (fun n ↦ y n) a ∩ square (fun n ↦ x n) (fun n ↦ y n) b) n := by
  sorry

end ConnectedPrefixes

/-! ### Squares in any position -/

namespace TiltedPrefixes
open Set
open ConnectedPrefixes (Connected)

/-- The closed square of side `n` with one corner at `(x n, y n)`, turned about this corner by the
angle `θ n`. -/
def square (x y θ : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ s ∈ Icc (0 : ℝ) n, ∃ t ∈ Icc (0 : ℝ) n,
    p = (x n + s * Real.cos (θ n) - t * Real.sin (θ n),
      y n + s * Real.sin (θ n) + t * Real.cos (θ n))}

/-- One square of each side `n ∈ S` tile the plane: the closed squares cover it, and their
interiors are disjoint. -/
def Tiles (S : Set ℕ) (x y θ : ℕ → ℝ) : Prop :=
  (∀ n ∈ S, 0 < n) ∧ ⋃ n ∈ S, square x y θ n = univ ∧
    ∀ m ∈ S, ∀ n ∈ S, m ≠ n → Disjoint (interior (square x y θ m)) (interior (square x y θ n))

variable {S : Set ℕ} {x y θ : ℕ → ℝ}

/-- **Parallel sides.** In a tiling of the plane by squares with different positive integer sides,
turned by any angles, any two angles differ by a multiple of a quarter turn. -/
theorem parallel_sides (h : Tiles S x y θ) : ∀ m ∈ S, ∀ n ∈ S,
    ∃ k : ℤ, θ m - θ n = k * (Real.pi / 2) := by
  sorry

/-- **Main theorem.** If the sides `1, …, 19` occur in a tiling of the plane by different squares in
any position, then the squares `1, …, n` are disconnected for some `n ≤ 19`. Here two squares are in
contact if they have a common point; a common corner is enough. -/
theorem not_connected (h : Tiles S x y θ) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬Connected (fun a b => (square x y θ a ∩ square x y θ b).Nonempty) n := by
  sorry

/-- The same if contact means a common segment of positive length. -/
theorem not_connected_by_segments (h : Tiles S x y θ) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬Connected
      (fun a b => ∃ p q : ℝ × ℝ, p ≠ q ∧ segment ℝ p q ⊆ square x y θ a ∩ square x y θ b) n := by
  sorry

/-- The same in terms of topology: for some `n ≤ 19` the union of the closed squares `1, …, n` is
not a connected set. -/
theorem union_not_connected (h : Tiles S x y θ) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬IsConnected (⋃ i ∈ Icc 1 n, square x y θ i) := by
  sorry

end TiltedPrefixes
