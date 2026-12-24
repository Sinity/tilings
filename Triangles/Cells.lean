module

public import Triangles.Basic
import Mathlib.Tactic

/-!
# Cells of the triangular grid

A cell `(e, i, j)` of the triangular grid is a half of the unit square with lower left corner
`(i, j)` in oblique coordinates: the lower left half, which points up, if `e = 0`, and the
upper right half, which points down, if `e = 1`.

If every cell lies in exactly one triangle of a family, then the triangles tile the plane.
-/

@[expose] public section

namespace Triangles
open Set

/-- The triangle of side `n` that points up, with lower left corner `(a, b)`, contains the cell. -/
def UpHas (a b : ℤ) (n : ℕ) (e i j : ℤ) : Prop := a ≤ i ∧ b ≤ j ∧ i + j + 1 + e ≤ a + b + n

/-- The triangle of side `n` that points down, with upper right corner `(a, b)`, contains the
cell. -/
def DownHas (a b : ℤ) (n : ℕ) (e i j : ℤ) : Prop := i < a ∧ j < b ∧ a + b ≤ i + j + e + n

/-- Every point lies in a closed cell of the grid. -/
theorem exists_cell (z : ℂ) : ∃ e i j : ℤ, (e = 0 ∨ e = 1) ∧
    (i ≤ cu z ∧ cu z < i + 1) ∧ (j ≤ cv z ∧ cv z < j + 1) ∧
    i + j + e ≤ cu z + cv z ∧ cu z + cv z ≤ i + j + e + 1 := by
  have h₁ := Int.floor_le (cu z)
  have h₂ := Int.lt_floor_add_one (cu z)
  have h₃ := Int.floor_le (cv z)
  have h₄ := Int.lt_floor_add_one (cv z)
  by_cases h : cu z + cv z ≤ ⌊cu z⌋ + ⌊cv z⌋ + 1
  · refine ⟨0, _, _, .inl rfl, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, ?_, ?_⟩ <;> push_cast <;> linarith
  · push Not at h
    refine ⟨1, _, _, .inr rfl, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, ?_, ?_⟩ <;> push_cast <;> linarith

variable {z : ℂ} {e i j a b : ℤ} {n : ℕ}

theorem mem_up_of_cell (hn : 0 < n) (h₁ : i ≤ cu z) (h₂ : j ≤ cv z)
    (h₃ : cu z + cv z ≤ i + j + e + 1) (h : UpHas a b n e i j) : z ∈ up (pt a b) n := by
  obtain ⟨g₁, g₂, g₃⟩ := h
  have g₁ : (a : ℝ) ≤ i := by exact_mod_cast g₁
  have g₂ : (b : ℝ) ≤ j := by exact_mod_cast g₂
  have g₃ : (i + j + 1 + e : ℝ) ≤ a + b + n := by exact_mod_cast g₃
  exact (mem_up hn).2 ⟨by linarith, by linarith, by linarith⟩

theorem mem_down_of_cell (hn : 0 < n) (h₁ : cu z < i + 1) (h₂ : cv z < j + 1)
    (h₃ : i + j + e ≤ cu z + cv z) (h : DownHas a b n e i j) : z ∈ down (pt a b) n := by
  obtain ⟨g₁, g₂, g₃⟩ := h
  have g₁ : (i + 1 : ℝ) ≤ a := by exact_mod_cast g₁
  have g₂ : (j + 1 : ℝ) ≤ b := by exact_mod_cast g₂
  have g₃ : (a + b : ℝ) ≤ i + j + e + n := by exact_mod_cast g₃
  have := (mem_down (x := a - n) (y := b - n) (z := z) hn).2
    ⟨by linarith, by linarith, by linarith⟩
  simpa using this

theorem upHas_of_interior (hn : 0 < n) (_he : e = 0 ∨ e = 1) (h₁ : cu z < i + 1)
    (h₂ : cv z < j + 1) (h₃ : i + j + e ≤ cu z + cv z)
    (h : z ∈ interior (up (pt a b) n)) : UpHas a b n e i j := by
  obtain ⟨g₁, g₂, g₃⟩ := mem_interior_up hn h
  have l₁ : a < i + 1 := by exact_mod_cast g₁.trans h₁
  have l₂ : b < j + 1 := by exact_mod_cast g₂.trans h₂
  have l₃ : i + j + e < a + b + n := by exact_mod_cast h₃.trans_lt g₃
  exact ⟨by omega, by omega, by omega⟩

theorem downHas_of_interior (hn : 0 < n) (h₁ : i ≤ cu z) (h₂ : j ≤ cv z)
    (h₃ : cu z + cv z ≤ i + j + e + 1) (h : z ∈ interior (down (pt a b) n)) :
    DownHas a b n e i j := by
  have e₁ : pt a b = pt ((a - n : ℝ) + n) ((b - n : ℝ) + n) := by simp
  rw [e₁] at h
  obtain ⟨g₁, g₂, g₃⟩ := mem_interior_down hn h
  have l₁ : (i : ℝ) < a := by linarith
  have l₂ : (j : ℝ) < b := by linarith
  have l₃ : (a + b : ℝ) < i + j + e + n + 1 := by linarith
  have l₁ : i < a := by exact_mod_cast l₁
  have l₂ : j < b := by exact_mod_cast l₂
  have l₃ : a + b < i + j + e + n + 1 := by exact_mod_cast l₃
  exact ⟨l₁, l₂, by omega⟩

/-- For each `n ∈ U` a triangle of side `n` that points up, with lower left corner `p n`, and for
each `n ∈ D` one that points down, with upper right corner `q n`. Together they cover the plane, and
the interiors of any two of them are disjoint. -/
structure Tiling (U D : Set ℕ) (p q : ℕ → ℂ) : Prop where
  cover : (⋃ n ∈ U, up (p n) n) ∪ (⋃ n ∈ D, down (q n) n) = univ
  up_up : ∀ m ∈ U, ∀ n ∈ U, m ≠ n → Disjoint (interior (up (p m) m)) (interior (up (p n) n))
  down_down : ∀ m ∈ D, ∀ n ∈ D, m ≠ n →
    Disjoint (interior (down (q m) m)) (interior (down (q n) n))
  up_down : ∀ m ∈ U, ∀ n ∈ D, Disjoint (interior (up (p m) m)) (interior (down (q n) n))

/-- From the grid to the plane. -/
theorem Tiling.of_grid {U D : Set ℕ} {p q : ℕ → ℤ × ℤ} (hU : ∀ n ∈ U, 1 ≤ n) (hD : ∀ n ∈ D, 1 ≤ n)
    (h : ∀ e i j : ℤ, e = 0 ∨ e = 1 → ∃! t : Bool × ℕ,
      if t.1 then t.2 ∈ D ∧ DownHas (q t.2).1 (q t.2).2 t.2 e i j
      else t.2 ∈ U ∧ UpHas (p t.2).1 (p t.2).2 t.2 e i j) :
    Tiling U D (fun n => pt (p n).1 (p n).2) (fun n => pt (q n).1 (q n).2) := by
  refine ⟨eq_univ_of_forall fun z => ?_, fun m hm n hn hmn => ?_, fun m hm n hn hmn => ?_,
    fun m hm n hn => ?_⟩
  · obtain ⟨e, i, j, he, hu, hv, hs⟩ := exists_cell z
    obtain ⟨⟨d, n⟩, ht, -⟩ := h e i j he
    cases d
    · obtain ⟨hn, ht⟩ : n ∈ U ∧ UpHas (p n).1 (p n).2 n e i j := by simpa using ht
      exact .inl (mem_biUnion hn (mem_up_of_cell (hU n hn) hu.1 hv.1 hs.2 ht))
    · obtain ⟨hn, ht⟩ : n ∈ D ∧ DownHas (q n).1 (q n).2 n e i j := by simpa using ht
      exact .inr (mem_biUnion hn (mem_down_of_cell (hD n hn) hu.2 hv.2 hs.1 ht))
  · refine Set.disjoint_left.2 fun z h₁ h₂ => hmn ?_
    obtain ⟨e, i, j, he, hu, hv, hs⟩ := exists_cell z
    have g₁ := upHas_of_interior (hU m hm) he hu.2 hv.2 hs.1 h₁
    have g₂ := upHas_of_interior (hU n hn) he hu.2 hv.2 hs.1 h₂
    exact congrArg Prod.snd ((h e i j he).unique (y₁ := (false, m)) (y₂ := (false, n))
      (by simpa using ⟨hm, g₁⟩) (by simpa using ⟨hn, g₂⟩))
  · refine Set.disjoint_left.2 fun z h₁ h₂ => hmn ?_
    obtain ⟨e, i, j, he, hu, hv, hs⟩ := exists_cell z
    have g₁ := downHas_of_interior (hD m hm) hu.1 hv.1 hs.2 h₁
    have g₂ := downHas_of_interior (hD n hn) hu.1 hv.1 hs.2 h₂
    exact congrArg Prod.snd ((h e i j he).unique (y₁ := (true, m)) (y₂ := (true, n))
      (by simpa using ⟨hm, g₁⟩) (by simpa using ⟨hn, g₂⟩))
  · refine Set.disjoint_left.2 fun z h₁ h₂ => ?_
    obtain ⟨e, i, j, he, hu, hv, hs⟩ := exists_cell z
    have g₁ := upHas_of_interior (hU m hm) he hu.2 hv.2 hs.1 h₁
    have g₂ := downHas_of_interior (hD n hn) hu.1 hv.1 hs.2 h₂
    have := (h e i j he).unique (y₁ := (false, m)) (y₂ := (true, n))
      (by simpa using ⟨hm, g₁⟩) (by simpa using ⟨hn, g₂⟩)
    simp at this

end Triangles
