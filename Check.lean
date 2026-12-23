module

public import Triangles

/-!
# Triangles: the verified statements

The plane is `ℂ`. Triangles are given by their three corners, so no definition from the
proof has to be trusted.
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
  exact ⟨O, p, q, hO, hO₁, h.cover, h.up_up, h.down_down, h.up_down⟩

end TrianglesCheck

#print axioms TrianglesCheck.equilateral
#print axioms TrianglesCheck.every_side_twice
#print axioms TrianglesCheck.infinitely_many_sides_once
