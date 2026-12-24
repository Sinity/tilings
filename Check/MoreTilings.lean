module

public import MoreTilings

/-!
# More tilings by different squares: the verified statements

Every statement is written out in inequalities between coordinates.

* A square of side `n` at `(x, y)` contains the unit cell with lower left corner
  `(u, v)` iff `x ≤ u < x + n` and `y ≤ v < y + n`.
* A region is a set `R` of unit cells: `R u v` says that the cell `(u, v)` belongs to it.
* `∃! n, …` over all cells of a region says that the squares cover it without overlap.
* `u / c` is integer division, rounded down. So the cells `(u, v)` with `R (u / c) (v / c)`
  form the region `R` scaled by `c`: each cell becomes a square of side `c`.
* Theorem S is about surfaces. Its definitions are in `MoreTilings/SurfaceStatement.lean`, a short
  file without proofs.
-/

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
  have e : HasHalfStripEnd R ↔ MoreTilings.HasHalfStrip R := by
    constructor
    · rintro ⟨a, b, h, hab, hs⟩
      exact ⟨a, b, h, hs.imp (fun g v hv => ⟨hab, g v hv⟩) (.imp (fun g v hv => ⟨hab, g v hv⟩)
        (.imp (fun g v hv => ⟨hab, g v hv⟩) (fun g v hv => ⟨hab, g v hv⟩)))⟩
    · rintro ⟨a, b, h, hs⟩
      have hab : a < b := by
        rcases hs with g | g | g | g <;> exact (g h le_rfl).1
      exact ⟨a, b, h, hab, hs.imp (fun g v hv => (g v hv).2) (.imp (fun g v hv => (g v hv).2)
        (.imp (fun g v hv => (g v hv).2) (fun g v hv => (g v hv).2)))⟩
  tfae_have 1 → 2 := by
    intro hno
    obtain ⟨B, hB⟩ := hR
    exact MoreTilings.tile_region hB hinf (e.not.1 hno)
  tfae_have 2 → 3 := by
    rintro ⟨C, hC⟩
    exact ⟨C + 1, _, by omega, hC (C + 1) (by omega)⟩
  tfae_have 3 → 1 := by
    rintro ⟨c, S, hc, x, y, h⟩
    exact e.not.2 (MoreTilings.Fills.no_halfStrip hc (x := x) (y := y) (S := S)
      fun u v => ⟨fun huv => (h u v).1 huv |>.exists, (h u v).2⟩)
  tfae_finish

/-- **Theorem M (a).** Let `f n` be the wanted number of squares of side `n`, possibly infinite.
The squares are the pairs `(n, i)` with `n ≥ 1` and `i < f n`; square `(n, i)` has side `n`
and lies on quarter-plane `k (n, i)` at `(x (n, i), y (n, i))`. If for every large `N` at most
`N^(97/100) / 2` of the numbers `1, …, N` have `f n = 0`, they tile infinitely many
quarter-planes `d = 0, 1, 2, …` at once. -/
theorem theorem_M_quarter_planes (f : ℕ → ℕ∞)
    (hf : ∃ N₁ : ℕ, ∀ N ≥ N₁, (((Finset.Icc 1 N).filter (fun n => f n = 0)).card : ℝ) ≤
      (N : ℝ) ^ ((97 : ℝ) / 100) / 2) :
    ∃ (k : ℕ × ℕ → ℕ) (x y : ℕ × ℕ → ℕ), ∀ d u v : ℕ,
      ∃! q : ℕ × ℕ, (1 ≤ q.1 ∧ (q.2 : ℕ∞) < f q.1) ∧ k q = d ∧
        x q ≤ u ∧ u < x q + q.1 ∧ y q ≤ v ∧ v < y q + q.1 :=
  MoreTilings.quarter_planes_multiplicity f hf

/-- **Theorem M (a), finitely many quarter-planes.** The same for `r ≥ 1` of them. -/
theorem theorem_M_finitely_many (r : ℕ) (hr : 1 ≤ r) (f : ℕ → ℕ∞)
    (hf : ∃ N₁ : ℕ, ∀ N ≥ N₁, (((Finset.Icc 1 N).filter (fun n => f n = 0)).card : ℝ) ≤
      (N : ℝ) ^ ((97 : ℝ) / 100) / 2) :
    ∃ (k : ℕ × ℕ → Fin r) (x y : ℕ × ℕ → ℕ), ∀ (d : Fin r) (u v : ℕ),
      ∃! q : ℕ × ℕ, (1 ≤ q.1 ∧ (q.2 : ℕ∞) < f q.1) ∧ k q = d ∧
        x q ≤ u ∧ u < x q + q.1 ∧ y q ≤ v ∧ v < y q + q.1 :=
  MoreTilings.finite_quarter_planes_multiplicity r hr f hf

/-- **Theorem M (b).** For the plane it is enough that the bound holds for infinitely many `N`. -/
theorem theorem_M_plane (f : ℕ → ℕ∞)
    (hf : ∀ N₁ : ℕ, ∃ N ≥ N₁, (((Finset.Icc 1 N).filter (fun n => f n = 0)).card : ℝ) ≤
      (N : ℝ) ^ ((97 : ℝ) / 100) / 2) :
    ∃ x y : ℕ × ℕ → ℤ, ∀ u v : ℤ,
      ∃! q : ℕ × ℕ, (1 ≤ q.1 ∧ (q.2 : ℕ∞) < f q.1) ∧
        (x q ≤ u ∧ u < x q + q.1) ∧ (y q ≤ v ∧ v < y q + q.1) :=
  MoreTilings.plane_multiplicity f hf

/-- **Theorem S.** There is a constant `C` such that every closed surface glued from `k ≥ 1` square
faces of side `L ≥ C k^(25/24)` can be tiled by squares of different sides without a fault line. -/
theorem theorem_S : ∃ C : ℝ, 0 < C ∧ ∀ {F : Type} [Fintype F] [Nonempty F]
    (G : MoreTilings.Gluing F) (L : ℕ), C * (Fintype.card F : ℝ) ^ ((25 : ℝ) / 24) ≤ L →
    ∃ (S : Finset ℕ) (place : ℕ → MoreTilings.Place F),
      G.IsTiling L S place ∧ G.NoFaultLine L S place :=
  MoreTilings.exists_tiling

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
        ((S \ Finset.Icc 1 n).card : ℝ) ≤ 4000 * (n : ℝ) ^ ((95 : ℝ) / 100)) :=
  MoreTilings.exists_small ε hε

end MoreTilingsCheck

#print axioms MoreTilingsCheck.theorem_D
#print axioms MoreTilingsCheck.theorem_M_quarter_planes
#print axioms MoreTilingsCheck.theorem_M_finitely_many
#print axioms MoreTilingsCheck.theorem_M_plane
#print axioms MoreTilingsCheck.theorem_S
#print axioms MoreTilingsCheck.theorem_E
