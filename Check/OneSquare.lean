module

public import Mathlib
public import SquareTilings

/-!
# One square of each size: the verified statements

Every statement below is written out with notions from Mathlib, almost always as
inequalities between coordinates, so no definition from the proof has to be trusted.
Conventions:

* A square of side `n` at `(x, y)` contains the unit cell with lower left corner
  `(u, v)` iff `x ≤ u < x + n` and `y ≤ v < y + n`. For real `u`, `v` the same
  inequalities say that the point `(u, v)` lies in the half-open square
  `[x, x + n) × [y, y + n)`.
* `∃! n, …` over all cells (or points) of a region says that the squares cover
  the region and do not overlap. The closed squares then cover it with disjoint
  interiors.
* Squares are indexed by their side, so each side is used exactly once.
* Coordinates in `ℕ` keep a square inside the quarter-plane.
* `two_slit_planes` uses compact sets in `ℂ`; its docstring explains the model.
-/

@[expose] public section

namespace OneSquareOfEachSize
open Finset

/-- The rectangle `[0, w] × [0, h]` is tiled by one square of each side in `S`. -/
def Tiles (w h : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x y : ℕ → ℕ, (∀ n ∈ S, 1 ≤ n ∧ x n + n ≤ w ∧ y n + n ≤ h) ∧
    ∀ u v, u < w → v < h → ∃! n, n ∈ S ∧ x n ≤ u ∧ u < x n + n ∧ y n ≤ v ∧ v < y n + n

/-- **Lemma 1 (filling).** `k` rectangles, indexed by `ι`, with sides in `[N/4, 4N]`. -/
theorem lemma_1 : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [Fintype ι] (w h : ι → ℕ) (X : Finset ℕ),
    (∀ i, N ≤ 4 * w i ∧ w i ≤ 4 * N ∧ N ≤ 4 * h i ∧ h i ≤ 4 * N) →
    (X.card : ℝ) + 16 * Fintype.card ι * (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) →
    ∃ S : ι → Finset ℕ, (∀ i, Tiles (w i) (h i) (S i)) ∧
      (∀ i, ∀ x ∈ S i, x ∉ X ∧ N ^ 995 ≤ x ^ 1000 ∧ 8 * x ≤ N) ∧
      (∀ i, ((S i).card : ℝ) ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 100)) ∧
      (∀ i j x, x ∈ S i → x ∈ S j → i = j) :=
  SquareTilings.avoiding

/-- **Lemma 2 (many squares).** `k` squares of side `L`, indexed by `κ`. -/
theorem lemma_2 : ∃ N₀ : ℕ, ∀ q L N : ℕ, N = L / q → 1 ≤ q → N₀ ≤ N → q ≤ N →
    ∀ {κ : Type} [Fintype κ] [Nonempty κ], ∀ F X : Finset ℕ,
    F.card ≤ q ^ 2 → (∀ x ∈ F, 1 ≤ x ∧ 4 * x ≤ N) →
    (X.card : ℝ) + 65 * Fintype.card κ * q ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 100)
      ≤ (N : ℝ) ^ ((97 : ℝ) / 100) →
    ∃ S : κ → Finset ℕ, (∀ a, Tiles L L (S a)) ∧ (∀ x ∈ F, ∃ a, x ∈ S a) ∧
      (∀ a, ∀ x ∈ S a, x ∈ F ∨ (x ∉ X ∧ N ^ 995 ≤ x ^ 1000 ∧ 8 * x ≤ N)) ∧
      (∀ a, ∀ x ∈ S a, 1 ≤ x ∧ x < L) ∧
      (∑ a, ((S a).card : ℝ) ≤ 65 * Fintype.card κ * q ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 100)) ∧
      (∀ a b x, x ∈ S a → x ∈ S b → a = b) :=
  SquareTilings.many_squares

/-- **Theorem 1.** For every `r ≥ 1`, squares of sides `1, 2, 3, …` tile `r`
quarter-planes at once. The square of side `n` is on quarter-plane `k n` at
`(x n, y n)`. The squares `1, …, n` stay within `C n^(37/24)` of the corners. -/
theorem theorem_1 (r : ℕ) (hr : 1 ≤ r) : ∃ (k : ℕ → Fin r) (x y : ℕ → ℕ),
    (∀ (c : Fin r) (u v : ℕ), ∃! n, 1 ≤ n ∧ k n = c ∧
      x n ≤ u ∧ u < x n + n ∧ y n ≤ v ∧ v < y n + n) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n i : ℕ, 1 ≤ i → i ≤ n →
      ((x i + i : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ((37 : ℝ) / 24) ∧
      ((y i + i : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ((37 : ℝ) / 24) :=
  SquareTilings.quarter_planes r hr

/-- The quarter-plane: Theorem 1 for `r = 1`. -/
theorem quarter_plane : ∃ x y : ℕ → ℕ, ∀ u v : ℕ,
    ∃! n, 1 ≤ n ∧ x n ≤ u ∧ u < x n + n ∧ y n ≤ v ∧ v < y n + n := by
  obtain ⟨k, x, y, h, -⟩ := theorem_1 1 le_rfl
  refine ⟨x, y, fun u v => ?_⟩
  have e (n : ℕ) : k n = 0 := Subsingleton.elim _ _
  simpa [e] using h 0 u v

/-- The half-plane `v ≥ 0`. -/
theorem half_plane : ∃ (x : ℕ → ℤ) (y : ℕ → ℕ), ∀ (u : ℤ) (v : ℕ),
    ∃! n : ℕ, 1 ≤ n ∧ (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n) :=
  SquareTilings.half_plane

/-- The plane with one extra square of any real side `s ≥ 0`. Square number `0` is
the extra one; square number `n ≥ 1` has side `n`. -/
theorem plane_with_extra_square (s : ℝ) (hs : 0 ≤ s) : ∃ x y : ℕ → ℝ, ∀ u v : ℝ,
    ∃! n : ℕ, (x n ≤ u ∧ u < x n + (if n = 0 then s else (n : ℝ))) ∧
      (y n ≤ v ∧ v < y n + (if n = 0 then s else (n : ℝ))) :=
  SquareTilings.plane_with_guest s hs

/-- **Theorem 2.** The same with one square of each positive rational side `q`,
at rational positions; `(u, v)` runs over all real points. -/
theorem theorem_2 (r : ℕ) (hr : 1 ≤ r) : ∃ (k : ℚ → Fin r) (x y : ℚ → ℚ),
    (∀ q, 0 < q → 0 ≤ x q ∧ 0 ≤ y q) ∧
    ∀ (c : Fin r) (u v : ℝ), 0 ≤ u → 0 ≤ v → ∃! q : ℚ, 0 < q ∧ k q = c ∧
      (((x q : ℝ) ≤ u ∧ u < x q + q) ∧ ((y q : ℝ) ≤ v ∧ v < y q + q)) :=
  SquareTilings.rational_quarter_planes r hr

/-- **Theorem 3.** Any set `F` of sides up to `n` is the exact set of small tiles
of a tiling of the square of side `L`, for every `L ≥ C n^(37/24)`. -/
theorem theorem_3 : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ F ⊆ Icc 1 n, ∀ L : ℕ,
    C * (n : ℝ) ^ ((37 : ℝ) / 24) ≤ L →
    ∃ S : Finset ℕ, Tiles L L S ∧ 1 < S.card ∧ S.filter (· ≤ n) = F :=
  SquareTilings.prescribed

/-- **Corollary.** The positive integers split into finite sets `P i`, each with at
least two elements and each tiling a square, of side `L i` in the given infinite set `A`. -/
theorem corollary (A : Set ℕ) (hA : A.Infinite) : ∃ (P : ℕ → Finset ℕ) (L : ℕ → ℕ),
    StrictMono L ∧ (∀ i, L i ∈ A ∧ Tiles (L i) (L i) (P i) ∧ 1 < (P i).card) ∧
    ∀ n, 1 ≤ n → ∃! i, n ∈ P i :=
  SquareTilings.partition A hA

/-- **Theorem 4.** A tiling of the plane by one square of each side `1, 2, 3, …` such that
* the squares `1, …, n` lie in a square of side at most `C n^(37/24)`;
* the squares can be laid in an order `σ 0, σ 1, …` in which each square after the
  first shares a segment of positive length with an earlier one, and at every
  moment every laid side is at most `C s^(25/24)` for every side `s` not yet laid,
  in particular for the smallest one. -/
theorem theorem_4 : ∃ x y : ℕ → ℤ,
    (∀ u v : ℤ, ∃! n : ℕ, 1 ≤ n ∧ (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ (a b : ℤ) (W : ℕ),
      (W : ℝ) ≤ C * (n : ℝ) ^ ((37 : ℝ) / 24) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n → a ≤ x i ∧ x i + i ≤ a + W ∧ b ≤ y i ∧ y i + i ≤ b + W) ∧
    ∃ σ : ℕ → ℕ, (∀ i, 1 ≤ σ i) ∧ Function.Injective σ ∧ (∀ n, 1 ≤ n → ∃ i, σ i = n) ∧
      (∀ i, 1 ≤ i → ∃ i' < i,
        ((x (σ i) + σ i = x (σ i') ∨ x (σ i') + σ i' = x (σ i)) ∧
          max (y (σ i)) (y (σ i')) < min (y (σ i) + σ i) (y (σ i') + σ i')) ∨
        ((y (σ i) + σ i = y (σ i') ∨ y (σ i') + σ i' = y (σ i)) ∧
          max (x (σ i)) (x (σ i')) < min (x (σ i) + σ i) (x (σ i') + σ i'))) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i s : ℕ, 1 ≤ s → (∀ i' ≤ i, σ i' ≠ s) →
        ∀ i' ≤ i, (σ i' : ℝ) ≤ C * (s : ℝ) ^ ((25 : ℝ) / 24) :=
  SquareTilings.plane

/-- **Theorem 4, lower bound.** In every tiling of the plane of this kind, a `w × l`
rectangle that contains the squares `1, …, n` has perimeter at least `2 n^(3/2)`. -/
theorem theorem_4_lower_bound (x y : ℕ → ℤ)
    (h : ∀ u v : ℤ, ∃! n : ℕ, 1 ≤ n ∧ (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n))
    (n : ℕ) (a b : ℤ) (w l : ℕ)
    (hin : ∀ i : ℕ, 1 ≤ i → i ≤ n → a ≤ x i ∧ x i + i ≤ a + w ∧ b ≤ y i ∧ y i + i ≤ b + l) :
    2 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * (w + l) :=
  SquareTilings.perimeter_lower h n a b w l hin

/-- **Theorem 1 for `r = 8`, two slit planes glued crosswise.** A point of the glued surface
is a complex number `w`, and it lies above the point `w ^ 2` of the plane. Square number `n` is
a compact set that `w ↦ w ^ 2` maps injectively onto a closed square of side `n`. The squares
cover the surface, and their interiors are disjoint. -/
theorem two_slit_planes : ∃ T : ℕ → Set ℂ,
    (∀ n, IsCompact (T n) ∧ Set.InjOn (fun w : ℂ => w ^ 2) (T n) ∧
      ∃ a b : ℝ, (fun w : ℂ => w ^ 2) '' T n =
        {z | (a ≤ z.re ∧ z.re ≤ a + n) ∧ (b ≤ z.im ∧ z.im ≤ b + n)}) ∧
    (∀ w, ∃ n, 1 ≤ n ∧ w ∈ T n) ∧
    ∀ m n, 1 ≤ m → 1 ≤ n → m ≠ n → Disjoint (interior (T m)) (interior (T n)) :=
  SquareTilings.slit_planes

/-- **Theorem 3, the exponent.** For the sets `F = {1, …, n}`, no exponent below `3/2` works. -/
theorem theorem_3_exponent (C e : ℝ) (H : ∀ n : ℕ, 1 ≤ n → ∃ (L : ℕ) (S : Finset ℕ),
    (L : ℝ) ≤ C * (n : ℝ) ^ e ∧ Tiles L L S ∧ Icc 1 n ⊆ S) : 3 / 2 ≤ e :=
  SquareTilings.exponent_lower H

/-- One square of each positive rational side tiles the half-plane `v ≥ 0`: the closed squares
cover it, and any two of them are separated by a horizontal or vertical line. -/
theorem rational_half_plane : ∃ x y : ℚ → ℚ, (∀ q, 0 < q → 0 ≤ y q) ∧
    (∀ u v : ℝ, 0 ≤ v → ∃ q : ℚ, 0 < q ∧ ((x q : ℝ) ≤ u ∧ u ≤ x q + q) ∧
      ((y q : ℝ) ≤ v ∧ v ≤ y q + q)) ∧
    ∀ p q, 0 < p → 0 < q → p ≠ q →
      x p + p ≤ x q ∨ x q + q ≤ x p ∨ y p + p ≤ y q ∨ y q + q ≤ y p :=
  SquareTilings.rational_half_plane

/-- Duijvestijn's example: 21 different squares tile the square of side 112. -/
theorem duijvestijn : ∃ S : Finset ℕ, S.card = 21 ∧ Tiles 112 112 S :=
  ⟨_, SquareTilings.Duijvestijn.tiling.2, SquareTilings.Duijvestijn.tiling.1⟩

end OneSquareOfEachSize

-- the printed proof of Theorem 1, without the growth bound
#print axioms SquareTilings.quarter_planes_by_doubling

#print axioms OneSquareOfEachSize.lemma_1
#print axioms OneSquareOfEachSize.lemma_2
#print axioms OneSquareOfEachSize.theorem_1
#print axioms OneSquareOfEachSize.quarter_plane
#print axioms OneSquareOfEachSize.half_plane
#print axioms OneSquareOfEachSize.plane_with_extra_square
#print axioms OneSquareOfEachSize.theorem_2
#print axioms OneSquareOfEachSize.theorem_3
#print axioms OneSquareOfEachSize.corollary
#print axioms OneSquareOfEachSize.theorem_4
#print axioms OneSquareOfEachSize.theorem_4_lower_bound
#print axioms OneSquareOfEachSize.two_slit_planes
#print axioms OneSquareOfEachSize.theorem_3_exponent
#print axioms OneSquareOfEachSize.rational_half_plane
#print axioms OneSquareOfEachSize.duijvestijn
