module

public import Mathlib.Data.Finset.Basic

/-!
# Tilings of integer rectangles by distinct squares

Everything here is in terms of unit cells: `Covers x y s u v` says that the
square of side `s` with lower left corner `(x, y)` contains the unit cell with
lower left corner `(u, v)`.
-/

@[expose] public section

namespace SquareTilings

def Covers (x y s u v : ℕ) : Prop := x ≤ u ∧ u < x + s ∧ y ≤ v ∧ v < y + s

/-- One square of each side in `S`, inside `[0, w] x [0, h]`, covering each unit
cell of that rectangle exactly once. -/
def TilesRect (w h : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x y : ℕ → ℕ, (∀ n ∈ S, 1 ≤ n ∧ x n + n ≤ w ∧ y n + n ≤ h) ∧
    ∀ u v, u < w → v < h → ∃! n, n ∈ S ∧ Covers (x n) (y n) n u v

end SquareTilings
