module

public import Check.MoreTilings
public import RealPositions

/-!
# The statements about every tiling, for squares at any real positions

`theorem_D` in `Check/MoreTilings.lean` and the lower bound in Theorem 4 of *One square of each size* are stated
there for squares at integer positions. Here the corners are at real positions, squares are closed
sets in `ℝ × ℝ`, and "without overlap" means that their interiors are disjoint.
-/

@[expose] public section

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
  have h := theorem_D R hR hinf
  tfae_have 1 → 2 := by
    intro h1
    obtain ⟨C, hC⟩ := (h.out 1 2).mp h1
    refine ⟨max C 1, fun c hc ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := hC c ((le_max_left _ _).trans hc)
    have h2 := RealPositions.tiles_of_cells (S := {n | 1 ≤ n}) (by simp) hxy
    rw [RealPositions.region_scale ((le_max_right _ _).trans hc)] at h2
    exact ⟨h2.1, _, _, h2.2.1, fun m hm n hn hne ↦ h2.2.2 hm hn hne⟩
  tfae_have 2 → 3 := by
    rintro ⟨C, hC⟩
    exact ⟨C + 1, _, by omega, hC (C + 1) (by omega)⟩
  tfae_have 3 → 1 := by
    rintro ⟨c, S, hc, h0, x, y, h1, h2⟩
    have h3 : RealPositions.Tiles (RealPositions.region fun u v ↦ R (u / c) (v / c)) S x y :=
      ⟨h0, h1.trans (RealPositions.region_scale hc).symm, fun m hm n hn hne ↦ h2 m hm n hn hne⟩
    have h4 := h.out 1 3
    exact h4.mpr ⟨c, S, hc, _, _, RealPositions.rounding h3⟩
  tfae_finish

/-- **Theorem 4 of the paper, lower bound.** If squares of sides `1, …, n` without overlap lie in a
`w × l` rectangle, for example in a tiling of the plane, its perimeter is at least `2 n ^ (3 / 2)`.
All positions and the sides of the rectangle are real numbers. -/
theorem theorem_4_lower_bound_real (x y : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i ≠ j →
      Disjoint (interior (square x y i)) (interior (square x y j)))
    (a b w l : ℝ) (hin : ∀ i ∈ Icc 1 n, square x y i ⊆ Icc a (a + w) ×ˢ Icc b (b + l)) :
    2 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * (w + l) :=
  RealPositions.perimeter hn (fun i hi j hj hne ↦ h i hi j hj hne) hin

end RealCheck

#print axioms RealCheck.theorem_D_real
#print axioms RealCheck.theorem_4_lower_bound_real
