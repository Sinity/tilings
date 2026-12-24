module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ENat.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! The statements of `Check/MoreTilings.lean` without proofs, and `RealCheck.theorem_D_real` of
`Check/RealPositions.lean`, for Comparator. -/

/-! ### Definitions, the same as in `MoreTilings/SurfaceStatement.lean` -/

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

end

/-! ### Statements -/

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

/-- One square of each side `n ∈ S` tiles the region: every cell of the region lies in
exactly one square, and the squares contain no other cells. -/
def Tiles (R : ℤ → ℤ → Prop) (S : Set ℕ) : Prop :=
  ∃ x y : ℕ → ℤ, ∀ u v,
    (R u v → ∃! n : ℕ, n ∈ S ∧ (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n)) ∧
    ∀ n ∈ S, (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n) → R u v

/-- **Theorem D.** For an infinite region with finitely many edges are equivalent:
no end is a half-strip; every large scaled copy can be tiled by one square of each side
`1, 2, 3, …`; some scaled copy can be tiled by squares of different sides. -/
theorem theorem_D (R : ℤ → ℤ → Prop) (hR : FinitelyManyEdges R)
    (hinf : {p : ℤ × ℤ | R p.1 p.2}.Infinite) :
    List.TFAE [
      ¬ HasHalfStripEnd R,
      ∃ C : ℕ, ∀ c : ℕ, C ≤ c → Tiles (fun u v => R (u / c) (v / c)) {n | 1 ≤ n},
      ∃ (c : ℕ) (S : Set ℕ), 1 ≤ c ∧ Tiles (fun u v => R (u / c) (v / c)) S] := by
  sorry

/-- **Theorem M (a).** Let `f n` be the wanted number of squares of side `n`, possibly infinite.
The squares are the pairs `(n, i)` with `n ≥ 1` and `i < f n`; square `(n, i)` has side `n`
and lies on quarter-plane `k (n, i)` at `(x (n, i), y (n, i))`. If for every large `N` at most
`N / (log N)^14` of the numbers `1, …, N` have `f n = 0`, they tile infinitely many
quarter-planes `d = 0, 1, 2, …` at once. -/
theorem theorem_M_quarter_planes (f : ℕ → ℕ∞)
    (hf : ∃ N₁ : ℕ, ∀ N ≥ N₁, (((Finset.Icc 1 N).filter (fun n => f n = 0)).card : ℝ) ≤
      N / Real.log N ^ 14) :
    ∃ (k : ℕ × ℕ → ℕ) (x y : ℕ × ℕ → ℕ), ∀ d u v : ℕ,
      ∃! q : ℕ × ℕ, (1 ≤ q.1 ∧ (q.2 : ℕ∞) < f q.1) ∧ k q = d ∧
        x q ≤ u ∧ u < x q + q.1 ∧ y q ≤ v ∧ v < y q + q.1 := by
  sorry

/-- **Theorem M (a), finitely many quarter-planes.** The same for `r ≥ 1` of them. -/
theorem theorem_M_finitely_many (r : ℕ) (hr : 1 ≤ r) (f : ℕ → ℕ∞)
    (hf : ∃ N₁ : ℕ, ∀ N ≥ N₁, (((Finset.Icc 1 N).filter (fun n => f n = 0)).card : ℝ) ≤
      N / Real.log N ^ 14) :
    ∃ (k : ℕ × ℕ → Fin r) (x y : ℕ × ℕ → ℕ), ∀ (d : Fin r) (u v : ℕ),
      ∃! q : ℕ × ℕ, (1 ≤ q.1 ∧ (q.2 : ℕ∞) < f q.1) ∧ k q = d ∧
        x q ≤ u ∧ u < x q + q.1 ∧ y q ≤ v ∧ v < y q + q.1 := by
  sorry

/-- **Theorem M (b).** For the plane it is enough that the bound holds for infinitely many `N`. -/
theorem theorem_M_plane (f : ℕ → ℕ∞)
    (hf : ∀ N₁ : ℕ, ∃ N ≥ N₁, (((Finset.Icc 1 N).filter (fun n => f n = 0)).card : ℝ) ≤
      N / Real.log N ^ 14) :
    ∃ x y : ℕ × ℕ → ℤ, ∀ u v : ℤ,
      ∃! q : ℕ × ℕ, (1 ≤ q.1 ∧ (q.2 : ℕ∞) < f q.1) ∧
        (x q ≤ u ∧ u < x q + q.1) ∧ (y q ≤ v ∧ v < y q + q.1) := by
  sorry

/-- **Theorem S.** There is a constant `C` such that every closed surface glued from `k ≥ 1` square
faces of side `L ≥ C k (log 2k)^21` can be tiled by squares of different sides without a fault line. -/
theorem theorem_S : ∃ C : ℝ, 0 < C ∧ ∀ {F : Type} [Fintype F] [Nonempty F]
    (G : MoreTilings.Gluing F) (L : ℕ), C * (Fintype.card F * Real.log (2 * Fintype.card F) ^ 21) ≤ L →
    ∃ (S : Finset ℕ) (place : ℕ → MoreTilings.Place F),
      G.IsTiling L S place ∧ G.NoFaultLine L S place := by
  sorry

/-- **Theorem E.** For every `ε > 0` and all large `n`, every square of side
`L ≥ (1 + ε) n^(3/2) / √3` can be tiled by one square of each side in a finite set `S` that contains
`1, …, n`. The squares lie inside, and every cell lies in exactly one of them. If `L ≤ n^1.51`, at
most `4000 n^0.95` squares have sides above `n`. -/
theorem theorem_E (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : ℕ,
    (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) / √3 ≤ L →
    ∃ S : Finset ℕ, Finset.Icc 1 n ⊆ S ∧ (∃ x y : ℕ → ℕ,
      (∀ s ∈ S, 1 ≤ s ∧ x s + s ≤ L ∧ y s + s ≤ L) ∧
      ∀ u v : ℕ, u < L → v < L →
        ∃! s, s ∈ S ∧ x s ≤ u ∧ u < x s + s ∧ y s ≤ v ∧ v < y s + s) ∧
      ((L : ℝ) ≤ (n : ℝ) ^ ((151 : ℝ) / 100) →
        ((S \ Finset.Icc 1 n).card : ℝ) ≤ 4000 * (n : ℝ) ^ ((95 : ℝ) / 100)) := by
  sorry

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

end RealCheck
