module

public import Triangles.Basic
public import SquareTilings.Plane
import Mathlib.Tactic

/-!
# Every side exactly twice

A tiling of the plane by one square of each side in `S` gives a tiling by equilateral
triangles in which every side in `S` occurs twice, once pointing up and once pointing down.
-/

@[expose] public section

namespace Triangles
open Set

/-- For each `n ∈ S`, a triangle of side `n` that points up, with lower left corner `p n`, and one
that points down, with upper right corner `q n`. Together they cover the plane, and
the interiors of any two of them are disjoint. -/
structure TwiceTiling (S : Set ℕ) (p q : ℕ → ℂ) : Prop where
  cover : ⋃ n ∈ S, (up (p n) n ∪ down (q n) n) = univ
  up_up : ∀ m ∈ S, ∀ n ∈ S, m ≠ n → Disjoint (interior (up (p m) m)) (interior (up (p n) n))
  down_down : ∀ m ∈ S, ∀ n ∈ S, m ≠ n →
    Disjoint (interior (down (q m) m)) (interior (down (q n) n))
  up_down : ∀ m ∈ S, ∀ n ∈ S, Disjoint (interior (up (p m) m)) (interior (down (q n) n))

/-- Shear a tiling by squares and cut every square along a diagonal. In the hypothesis, the square
of side `n` consists of the unit cells `(u, v)` with `x n ≤ u < x n + n` and `y n ≤ v < y n + n`. -/
theorem twiceTiling_of_squares {S : Set ℕ} (hS : ∀ n ∈ S, 0 < n) (x y : ℕ → ℤ)
    (h : ∀ u v : ℤ, ∃! n : ℕ, n ∈ S ∧ (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n)) :
    TwiceTiling S (fun n => pt (x n) (y n)) (fun n => pt (x n + n) (y n + n)) := by
  -- a point strictly inside two squares lies in a cell of both
  have cell : ∀ (a : ℤ) (n : ℕ) (r : ℝ), (a : ℝ) < r → r < a + n → a ≤ ⌊r⌋ ∧ ⌊r⌋ < a + n :=
    fun a n r h₁ h₂ => ⟨Int.le_floor.2 h₁.le, Int.floor_lt.2 (by exact_mod_cast h₂)⟩
  have same : ∀ m ∈ S, ∀ n ∈ S, ∀ z : ℂ,
      ((x m : ℝ) < cu z ∧ cu z < x m + m) → ((y m : ℝ) < cv z ∧ cv z < y m + m) →
      ((x n : ℝ) < cu z ∧ cu z < x n + n) → ((y n : ℝ) < cv z ∧ cv z < y n + n) → m = n :=
    fun m hm n hn z h₁ h₂ h₃ h₄ => (h ⌊cu z⌋ ⌊cv z⌋).unique
      ⟨hm, cell _ _ _ h₁.1 h₁.2, cell _ _ _ h₂.1 h₂.2⟩
      ⟨hn, cell _ _ _ h₃.1 h₃.2, cell _ _ _ h₄.1 h₄.2⟩
  refine ⟨eq_univ_of_forall fun z => ?_, fun m hm n hn hmn => ?_, fun m hm n hn hmn => ?_,
    fun m hm n hn => ?_⟩
  · obtain ⟨n, ⟨hn, h₁, h₂⟩, -⟩ := h ⌊cu z⌋ ⌊cv z⌋
    have bound : ∀ (a : ℤ) (r : ℝ), a ≤ ⌊r⌋ ∧ ⌊r⌋ < a + n → (a : ℝ) ≤ r ∧ r ≤ a + n :=
      fun a r hr => ⟨Int.le_floor.1 hr.1, by exact_mod_cast (Int.floor_lt.1 hr.2).le⟩
    have b₁ := bound _ _ h₁
    have b₂ := bound _ _ h₂
    refine mem_biUnion hn ?_
    rcases le_total (cu z + cv z) (x n + y n + n) with hz | hz
    · exact .inl ((mem_up (hS n hn)).2 ⟨b₁.1, b₂.1, hz⟩)
    · exact .inr ((mem_down (hS n hn)).2 ⟨b₁.2, b₂.2, hz⟩)
  · refine Set.disjoint_left.2 fun z h₁ h₂ => hmn ?_
    obtain ⟨a₁, a₂, a₃⟩ := mem_interior_up (hS m hm) h₁
    obtain ⟨b₁, b₂, b₃⟩ := mem_interior_up (hS n hn) h₂
    exact same m hm n hn z ⟨a₁, by linarith⟩ ⟨a₂, by linarith⟩ ⟨b₁, by linarith⟩ ⟨b₂, by linarith⟩
  · refine Set.disjoint_left.2 fun z h₁ h₂ => hmn ?_
    obtain ⟨a₁, a₂, a₃⟩ := mem_interior_down (hS m hm) h₁
    obtain ⟨b₁, b₂, b₃⟩ := mem_interior_down (hS n hn) h₂
    exact same m hm n hn z ⟨by linarith, a₁⟩ ⟨by linarith, a₂⟩ ⟨by linarith, b₁⟩ ⟨by linarith, b₂⟩
  · refine Set.disjoint_left.2 fun z h₁ h₂ => ?_
    obtain ⟨a₁, a₂, a₃⟩ := mem_interior_up (hS m hm) h₁
    obtain ⟨b₁, b₂, b₃⟩ := mem_interior_down (hS n hn) h₂
    obtain rfl := same m hm n hn z ⟨a₁, by linarith⟩ ⟨a₂, by linarith⟩ ⟨by linarith, b₁⟩
      ⟨by linarith, b₂⟩
    linarith

/-- **Theorem.** The plane can be tiled by equilateral triangles so that every side `1, 2, 3, …`
occurs exactly twice, once pointing up and once pointing down. -/
theorem exists_twiceTiling : ∃ p q : ℕ → ℂ, TwiceTiling {n | 1 ≤ n} p q := by
  obtain ⟨x, y, h, -⟩ := SquareTilings.plane
  exact ⟨_, _, twiceTiling_of_squares (fun n hn => hn) x y h⟩

end Triangles
