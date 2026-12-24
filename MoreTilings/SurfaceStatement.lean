module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.DeriveFintype

/-!
# Surfaces glued from squares: the definitions

A closed surface is glued from square faces along their sides. `Gluing` pairs the sides. Every
face is the square `[0, L) × [0, L)` with its own coordinates. A tile is a square inside one
face, or a square across a glued edge, which covers one rectangle on each side of the edge.
-/

@[expose] public section

namespace MoreTilings

/-- An axis-parallel rectangle of unit cells: lower left corner, width and height. -/
@[ext] structure Rect where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ

/-- The unit cell `(u, v)` lies in the rectangle. -/
def Rect.Contains (r : Rect) (u v : ℕ) : Prop :=
  (r.x ≤ u ∧ u < r.x + r.w) ∧ (r.y ≤ v ∧ v < r.y + r.h)

/-- The four sides of a square face. -/
inductive Side | left | right | bottom | top
  deriving DecidableEq, Fintype

/-- The rectangle of length `n` and depth `d` at a side of the face `[0, L)²`. It occupies the
positions from `p` to `p + n` along that side. -/
def strip (L : ℕ) (s : Side) (p n d : ℕ) : Rect :=
  match s with
  | .left => ⟨0, p, d, n⟩
  | .right => ⟨L - d, p, d, n⟩
  | .bottom => ⟨p, 0, n, d⟩
  | .top => ⟨p, L - d, n, d⟩

variable {F : Type}

/-- The sides of the faces are glued in pairs: side `e` to side `other e`, with the direction
reversed if `rev e` is true. Directions are those of increasing coordinates. -/
structure Gluing (F : Type) where
  other : F × Side → F × Side
  rev : F × Side → Bool
  other_other : ∀ e, other (other e) = e
  other_ne : ∀ e, other e ≠ e
  rev_other : ∀ e, rev (other e) = rev e

/-- Position of a tile: with lower left corner `(x, y)` inside the face `f`, or across the
glued edge at side `e`, where it occupies the positions from `p` on along `e` and reaches to
the depth `d` into the face of `e`. -/
inductive Place (F : Type)
  | inside (f : F) (x y : ℕ)
  | across (e : F × Side) (p d : ℕ)

/-- A square of side `n` at this position fits on the surface made from faces of side `L`. -/
def Place.Fits (L n : ℕ) : Place F → Prop
  | .inside _ x y => x + n ≤ L ∧ y + n ≤ L
  | .across _ p d => p + n ≤ L ∧ 0 < d ∧ d < n

/-- The rectangles that a square of side `n` covers on the faces: itself, or its two halves on
both sides of a glued edge. -/
def Gluing.parts (G : Gluing F) (L n : ℕ) : Place F → Set (F × Rect)
  | .inside f x y => {(f, ⟨x, y, n, n⟩)}
  | .across e p d => {(e.1, strip L e.2 p n d),
      ((G.other e).1, strip L (G.other e).2 (if G.rev e then L - p - n else p) n (n - d))}

/-- One square of each side `n ∈ S` tiles the surface: every cell of every face lies in exactly
one part of one square. -/
def Gluing.IsTiling (G : Gluing F) (L : ℕ) (S : Finset ℕ) (place : ℕ → Place F) : Prop :=
  (∀ n ∈ S, 1 ≤ n ∧ (place n).Fits L n) ∧
    ∀ f u v, u < L → v < L → ∃! q : ℕ × Rect, q.1 ∈ S ∧ (f, q.2) ∈ G.parts L q.1 (place q.1) ∧
      q.2.Contains u v

/-- Every glued edge is crossed by a square, and every vertical line `x = t` and every
horizontal line `y = t` across a face passes through the interior of a part of a square. -/
def Gluing.NoFaultLine (G : Gluing F) (L : ℕ) (S : Finset ℕ) (place : ℕ → Place F) : Prop :=
  (∀ e, ∃ n ∈ S, ∃ p d, place n = .across e p d ∨ place n = .across (G.other e) p d) ∧
    ∀ f t, 0 < t → t < L →
      (∃ n ∈ S, ∃ r, (f, r) ∈ G.parts L n (place n) ∧ r.x < t ∧ t < r.x + r.w) ∧
      ∃ n ∈ S, ∃ r, (f, r) ∈ G.parts L n (place n) ∧ r.y < t ∧ t < r.y + r.h

end MoreTilings
