module

public import Mathlib

@[expose] public section

/-!
The definitions and statements of `Check/ThreeOddTiles.lean`, without proofs and with Mathlib only.
-/

namespace ThreeOddTiles

/-! ### The plane -/

/-- The point `(x, y)` lies in the closed square of side `n` with lower left corner `p`. -/
def InSquare (p : ℤ × ℤ) (n : ℕ) (x y : ℝ) : Prop :=
  p.1 ≤ x ∧ x ≤ (p.1:ℝ) + n ∧ p.2 ≤ y ∧ y ≤ (p.2:ℝ) + n

/-- The point `(x, y)` lies in the interior of this square. -/
def Inside (p : ℤ × ℤ) (n : ℕ) (x y : ℝ) : Prop :=
  (p.1:ℝ) < x ∧ x < (p.1:ℝ) + n ∧ (p.2:ℝ) < y ∧ y < (p.2:ℝ) + n

/-- `a`, `b`, `c` and all positive even numbers. -/
def sides (a b c : ℕ) : Set ℕ := {n | n = a ∨ n = b ∨ n = c ∨ (0 < n ∧ n % 2 = 0)}

/-- For odd `a < b < c` the squares of sides `a, b, c, 2, 4, 6, ...`, one of each, tile the plane:
they cover it, their interiors are disjoint, and only finitely many meet any bounded box. -/
theorem plane (a b c : ℕ) (ab : a < b) (bc : b < c)
    (oa : a % 2 = 1) (ob : b % 2 = 1) (oc : c % 2 = 1) :
    ∃ corner : ℕ → ℤ × ℤ,
      (∀ x y : ℝ, ∃ n ∈ sides a b c, InSquare (corner n) n x y) ∧
      (∀ x y : ℝ, ∀ n ∈ sides a b c, ∀ m ∈ sides a b c,
        Inside (corner n) n x y → Inside (corner m) m x y → n = m) ∧
      ∀ B : ℕ, {n ∈ sides a b c | ∃ x y : ℝ, -(B:ℝ) ≤ x ∧ x ≤ B ∧ -(B:ℝ) ≤ y ∧ y ≤ B ∧
        InSquare (corner n) n x y}.Finite := by
  sorry

/-! ### Rectangles -/

/-- The squares with sides in `S`, one of each, tile the `w × h` rectangle. Each side has a lower
left corner `(x n, y n)`, each square lies in the rectangle, and every unit cell `(u, v)` of the
rectangle lies in exactly one square. -/
def Tiles (w h : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x y : ℕ → ℕ, (∀ n ∈ S, 1 ≤ n ∧ x n + n ≤ w ∧ y n + n ≤ h) ∧
    ∀ u v, u < w → v < h → ∃! n, n ∈ S ∧ x n ≤ u ∧ u < x n + n ∧ y n ≤ v ∧ v < y n + n

/-- Some rectangle is tiled by different squares whose odd sides are exactly `a`, `b`, `c`. -/
def Realizable (a b c : ℕ) : Prop :=
  ∃ (W H : ℕ) (E : Finset ℕ), (∀ n ∈ E, n % 2 = 0) ∧
    Tiles W H (insert a (insert b (insert c E)))

/-- The two rectangles `w × h` and `u × v` can be tiled so that no side is used twice. -/
def TwoBoxes (w h u v : ℕ) : Prop :=
  ∃ S T : Finset ℕ, Tiles w h S ∧ Tiles u v T ∧ Disjoint S T

/-- Three different odd numbers in increasing order. -/
def OddTriple (a b c : ℕ) : Prop :=
  a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ a < b ∧ b < c

open scoped Classical in
/-- The pairs `(a, b)` such that `a < b < c` are odd and not realizable. -/
noncomputable def exceptions (c : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range c ×ˢ Finset.range c).filter fun p =>
    OddTriple p.1 p.2 c ∧ ¬ Realizable p.1 p.2 c

/-- The exact reduction to two rectangles of half the size. -/
theorem reduction (a b c : ℕ) (h : OddTriple a b c) :
    Realizable a b c ↔ TwoBoxes ((b - a) / 2) ((c + a) / 2) ((c - a) / 2) ((b + a) / 2) := by
  sorry

/-- A necessary condition. In particular `(b - a) ^ 2 ≥ 2 * c`. -/
theorem necessary (a b c : ℕ) (h : OddTriple a b c) (r : Realizable a b c) :
    3 * (c + a) ≤ ((b - a) / 2 + 1) * (b - a + 1) ∧ 2 * c ≤ (b - a) ^ 2 := by
  sorry

/-- The sides 1, 129, 131 are possible. -/
theorem example_ : Realizable 1 129 131 := by
  sorry

/-- For every odd `c` at least about `c^(3/2) / 64` triples with largest side `c` fail. -/
theorem many_exceptions (c : ℕ) (odd : c % 2 = 1) :
    c / 16 * (c.sqrt / 4) ≤ (exceptions c).card := by
  sorry

/-- If all sufficiently large pairs of rectangles whose longer sides are at most a constant times
the square of the shorter side can be tiled with no side used twice, then a triple is realizable
as soon as `(b - a) ^ 2` is at least a constant times `c`, and at most a constant times `c^(3/2)`
triples with largest side `c` fail. The paper proves the hypothesis; that proof is not in Lean. -/
theorem few_exceptions (s E : ℕ)
    (filling : ∀ w h u v : ℕ, s ≤ min w h → E * max w h ≤ (min w h) ^ 2 →
      s ≤ min u v → E * max u v ≤ (min u v) ^ 2 → TwoBoxes w h u v) :
    (∀ a b c : ℕ, OddTriple a b c → 4 * (s ^ 2 + E + 1) * c ≤ (b - a) ^ 2 → Realizable a b c) ∧
    ∀ c : ℕ, c % 2 = 1 → (exceptions c).card ≤ c * (4 * (s ^ 2 + E + 1) * (c.sqrt + 1)) := by
  sorry

end ThreeOddTiles
