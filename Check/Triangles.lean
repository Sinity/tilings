module

public import Triangles

/-!
# Triangles: the verified statements

The plane is `ℂ`. Triangles are given by their three corners, so no definition from the proof has
to be trusted.
-/

@[expose] public section

namespace TrianglesCheck
open Set

/-- The third corner of the equilateral triangle on `0` and `1`. -/
noncomputable def ω : ℂ := ⟨1 / 2, √3 / 2⟩

/-- The triangle with corners `p`, `p + n`, `p + n ω`. It points up. -/
noncomputable def up (p : ℂ) (n : ℕ) : Set ℂ := convexHull ℝ {p, p + n, p + n * ω}

/-- The triangle with corners `q`, `q - n`, `q - n ω`. It points down. -/
noncomputable def down (q : ℂ) (n : ℕ) : Set ℂ := convexHull ℝ {q, q - n, q - n * ω}

/-- These triangles are equilateral with side `n`. -/
theorem equilateral (p q : ℂ) (n : ℕ) :
    (dist p (p + n) = n ∧ dist p (p + n * ω) = n ∧ dist (p + n) (p + n * ω) = n) ∧
    (dist q (q - n) = n ∧ dist q (q - n * ω) = n ∧ dist (q - n) (q - n * ω) = n) :=
  ⟨Triangles.up_equilateral p n, Triangles.down_equilateral q n⟩

/-- **Every side exactly twice.** One triangle of each side `n ≥ 1` that points up and one that
points down cover the plane, and the interiors of any two of them are disjoint. -/
theorem every_side_twice : ∃ p q : ℕ → ℂ,
    (⋃ n ∈ {n : ℕ | 1 ≤ n}, (up (p n) n ∪ down (q n) n)) = univ ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≠ n →
      Disjoint (interior (up (p m) m)) (interior (up (p n) n)) ∧
      Disjoint (interior (down (q m) m)) (interior (down (q n) n))) ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Disjoint (interior (up (p m) m)) (interior (down (q n) n)) := by
  obtain ⟨p, q, h⟩ := Triangles.exists_twiceTiling
  exact ⟨p, q, h.cover, fun m n hm hn hmn => ⟨h.up_up m hm n hn hmn, h.down_down m hm n hn hmn⟩,
    fun m n hm hn => h.up_down m hm n hn⟩

/-- **Infinitely many sides once.** For an infinite set `O` of sides: one triangle of each side `n ≥
1` that points up, and one of each side `n ≥ 1` outside `O` that points down, cover the plane, and
the interiors of any two of them are disjoint. -/
theorem infinitely_many_sides_once : ∃ (O : Set ℕ) (p q : ℕ → ℂ), O.Infinite ∧ (∀ n ∈ O, 1 ≤ n) ∧
    (⋃ n ∈ {n : ℕ | 1 ≤ n}, up (p n) n) ∪ (⋃ n ∈ {n : ℕ | 1 ≤ n} \ O, down (q n) n) = univ ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≠ n → Disjoint (interior (up (p m) m)) (interior (up (p n) n))) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ∉ O → n ∉ O → m ≠ n →
      Disjoint (interior (down (q m) m)) (interior (down (q n) n))) ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → n ∉ O →
      Disjoint (interior (up (p m) m)) (interior (down (q n) n)) := by
  obtain ⟨O, p, q, hO, hO₁, h⟩ := Triangles.exists_onceTwiceTiling
  exact ⟨O, p, q, hO, hO₁, h.cover, fun m n hm hn => h.up_up m hm n hn,
    fun m n hm hn hmO hnO => h.down_down m ⟨hm, hmO⟩ n ⟨hn, hnO⟩,
    fun m n hm hn hnO => h.up_down m hm n ⟨hn, hnO⟩⟩

/-- **Any one side once.** One triangle of each side `n ≥ 1` that points up, and one of each side
except `m` that points down, cover the plane, and the interiors of any two of them are disjoint. So
the side `m` occurs once and every other side twice. -/
theorem any_side_once (m : ℕ) (hm : 1 ≤ m) : ∃ p q : ℕ → ℂ,
    (⋃ n ∈ {n : ℕ | 1 ≤ n}, up (p n) n) ∪ (⋃ n ∈ {n : ℕ | 1 ≤ n ∧ n ≠ m}, down (q n) n) = univ ∧
    (∀ k n : ℕ, 1 ≤ k → 1 ≤ n → k ≠ n →
      Disjoint (interior (up (p k) k)) (interior (up (p n) n))) ∧
    (∀ k n : ℕ, 1 ≤ k → 1 ≤ n → k ≠ m → n ≠ m → k ≠ n →
      Disjoint (interior (down (q k) k)) (interior (down (q n) n))) ∧
    ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n ≠ m →
      Disjoint (interior (up (p k) k)) (interior (down (q n) n)) := by
  obtain ⟨p, q, h⟩ := Triangles.exists_side_once hm
  exact ⟨p, q, h.cover, fun k n hk hn => h.up_up k hk n hn,
    fun k n hk hn hkm hnm => h.down_down k ⟨hk, hkm⟩ n ⟨hn, hnm⟩,
    fun k n hk hn hnm => h.up_down k hk n ⟨hn, hnm⟩⟩

open scoped Classical in
/-- **Positive upper density.** One triangle of each side in `U` that points up and one of each side
in `D` that points down cover the plane, and the interiors of any two of them are disjoint. Every
side `n ≥ 1` lies in `U` or in `D`, so it occurs once or twice. For infinitely many `N`, at least
`N / 69` of the sides `1, …, N` occur once. -/
theorem positive_upper_density : ∃ (U D : Set ℕ) (p q : ℕ → ℂ), U ∪ D = {n | 1 ≤ n} ∧
    (⋃ n ∈ U, up (p n) n) ∪ (⋃ n ∈ D, down (q n) n) = univ ∧
    (∀ m ∈ U, ∀ n ∈ U, m ≠ n → Disjoint (interior (up (p m) m)) (interior (up (p n) n))) ∧
    (∀ m ∈ D, ∀ n ∈ D, m ≠ n → Disjoint (interior (down (q m) m)) (interior (down (q n) n))) ∧
    (∀ m ∈ U, ∀ n ∈ D, Disjoint (interior (up (p m) m)) (interior (down (q n) n))) ∧
    ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (N : ℝ) / 69 ≤ ((Finset.Icc 1 N).filter fun n => ¬(n ∈ U ∧ n ∈ D)).card := by
  obtain ⟨U, D, p, q, hUD, h, dense⟩ := Triangles.exists_dense_tiling
  refine ⟨U, D, p, q, hUD, h.cover, h.up_up, h.down_down, h.up_down, fun N₀ => ?_⟩
  obtain ⟨N, hN, count⟩ := dense N₀
  refine ⟨N, hN, ?_⟩
  rw [div_le_iff₀ (by norm_num), mul_comm]
  exact_mod_cast count

open scoped Classical in
/-- **Squares with some sides missing.** Suppose that for infinitely many `N` at most `N ^ (97 /
100) / 2` of the numbers `1, …, N` lie in `Z`. Then one square of each side `n ≥ 1` outside `Z`
tiles the plane: every unit cell `(u, v)` lies in exactly one of them. -/
theorem squares_with_missing_sides (Z : Set ℕ) (few : ∀ N₁ : ℕ, ∃ N ≥ N₁,
      (((Finset.Icc 1 N).filter fun n => n ∈ Z).card : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) / 2) :
    ∃ x y : ℕ → ℤ, ∀ u v : ℤ, ∃! n : ℕ, (1 ≤ n ∧ n ∉ Z) ∧
      (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n) :=
  Triangles.exists_square_tiling Z few

end TrianglesCheck

#print axioms TrianglesCheck.equilateral
#print axioms TrianglesCheck.every_side_twice
#print axioms TrianglesCheck.infinitely_many_sides_once
#print axioms TrianglesCheck.any_side_once
#print axioms TrianglesCheck.positive_upper_density
#print axioms TrianglesCheck.squares_with_missing_sides
