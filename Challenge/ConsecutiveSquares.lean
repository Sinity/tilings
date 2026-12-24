module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-!
# Consecutive squares in disjoint rectangles

Bernardo Recamán Santos asked whether the squares of side lengths 1 through n
can be split into two or more groups, each tiling a rectangle and containing
at least two squares. The first theorem gives such a partition for every
sufficiently large n. It gives no practical threshold or smallest example.

Each square is used once. Coordinates and the rectangle sides are real.
Containment, pairwise disjoint interiors and equality of areas imply that
each closed rectangle is covered. A point left uncovered by a finite union
of closed squares would have a relative neighbourhood of positive area.

Question: https://mathoverflow.net/questions/332294

Author: Sinity. OpenAI Codex (GPT-6.3 Astra) agents and Anthropic Claude
(Fable 5.2) developed the mathematical argument. Codex agents produced
the Lean proof and this port. No human mathematical review is claimed.

The definition of `Tiles` and the existential statement are from max-otc's
Left to Solve formalisation. The proof, including `PartitionAt`, is adapted
from Sinity's submission. Both files are under Apache-2.0. This version
exposes the definitions and replaces the statement import with its text.
* https://github.com/Sinity/open-math-agents/blob/402aad08b2d43f25131dde5879e257a6815d5022/statements/mo-332294.lean
* https://github.com/Sinity/open-math-agents/blob/402aad08b2d43f25131dde5879e257a6815d5022/proofs/mo-332294.lean
-/

namespace OMA.S_mo_332294

/-- The squares with side lengths in `S` tile some rectangle `[0,a] x [0,b]`. -/
@[expose] def Tiles (S : Finset ℕ) : Prop :=
  ∃ (a b : ℝ) (x y : ℕ → ℝ), 0 < a ∧ 0 < b ∧
    (∀ i ∈ S, 0 ≤ x i ∧ x i + (i : ℝ) ≤ a ∧ 0 ≤ y i ∧ y i + (i : ℝ) ≤ b) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (x i + (i : ℝ) ≤ x j ∨ x j + (j : ℝ) ≤ x i ∨
       y i + (i : ℝ) ≤ y j ∨ y j + (j : ℝ) ≤ y i)) ∧
    (∑ i ∈ S, ((i : ℝ) ^ 2)) = a * b

end OMA.S_mo_332294

namespace Consecutive
open Finset

/-- A partition of the side lengths 1 through n into at least two disjoint
groups. Each group has at least two elements and tiles its own rectangle. -/
@[expose] def PartitionAt (n : ℕ) : Prop :=
  ∃ P : Finset (Finset ℕ), 2 ≤ P.card ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
    P.sup id = Finset.Icc 1 n ∧
    ∀ S ∈ P, 2 ≤ S.card ∧ OMA.S_mo_332294.Tiles S

end Consecutive

/-- Every sufficiently long initial segment of side lengths works. -/
theorem Consecutive.all_large : ∃ n₀ : ℕ, ∀ n ≥ n₀, Consecutive.PartitionAt n := by
  sorry

/-- In particular there is such a partition for some n greater than two. -/
theorem OMA.solution : ∃ n : ℕ, 2 < n ∧ ∃ P : Finset (Finset ℕ),
    2 ≤ P.card ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
    P.sup id = Finset.Icc 1 n ∧
    ∀ S ∈ P, 2 ≤ S.card ∧ OMA.S_mo_332294.Tiles S := by
  sorry

namespace ConsecutiveInteger

/-- The squares with side lengths in `S` tile some rectangle `[0,a] x [0,b]`, and the corner
`(x i, y i)` of each square has integer coordinates. The squares lie in the rectangle, do not overlap
and have its total area, so they cover it. -/
@[expose] def Tiles (S : Finset ℕ) : Prop :=
  ∃ (a b : ℕ) (x y : ℕ → ℕ), 0 < a ∧ 0 < b ∧
    (∀ i ∈ S, x i + i ≤ a ∧ y i + i ≤ b) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i)) ∧
    ∑ i ∈ S, i ^ 2 = a * b

/-- A partition of the side lengths 1 through n into at least two disjoint groups. Each group has at
least two elements and tiles its own rectangle, with integer coordinates. -/
@[expose] def PartitionAt (n : ℕ) : Prop :=
  ∃ P : Finset (Finset ℕ), 2 ≤ P.card ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
    P.sup id = Finset.Icc 1 n ∧ ∀ S ∈ P, 2 ≤ S.card ∧ Tiles S

/-- Every sufficiently long initial segment of side lengths works, with integer coordinates. -/
theorem all_large : ∃ n₀ : ℕ, ∀ n ≥ n₀, PartitionAt n := by
  sorry

end ConsecutiveInteger
