module

public import MoreTilings.Plane

/-!
# Tilings by different squares with some sides missing
-/

@[expose] public section

namespace Triangles
open Finset

open scoped Classical in
/-- **Lemma 6.** Let `Z` be a set of sides that contains at most `N ^ (97 / 100) / 2` of the numbers
`1, …, N`, for infinitely many `N`. Then one square of each side `n ≥ 1` outside `Z` tiles the
plane. The square of side `n` consists of the unit cells `(u, v)` with `x n ≤ u < x n + n` and
`y n ≤ v < y n + n`. -/
theorem exists_square_tiling (Z : Set ℕ) (hZ : ∀ N₁ : ℕ, ∃ N ≥ N₁,
      (#{n ∈ Icc 1 N | n ∈ Z} : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) / 2) :
    ∃ x y : ℕ → ℤ, ∀ u v : ℤ, ∃! n : ℕ, (1 ≤ n ∧ n ∉ Z) ∧
      (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n) := by
  let f : ℕ → ℕ∞ := fun n => if n ∈ Z then 0 else 1
  have copy : ∀ q : ℕ × ℕ, MoreTilings.IsCopy f q ↔ (1 ≤ q.1 ∧ q.1 ∉ Z) ∧ q.2 = 0 := by
    intro q
    by_cases h : q.1 ∈ Z <;> simp [MoreTilings.IsCopy, f, h]
  obtain ⟨N₂, hN₂⟩ := MoreTilings.half_power_le
  obtain ⟨x, y, h⟩ := MoreTilings.plane_multiplicity f fun N₁ => by
    obtain ⟨N, hN, h⟩ := hZ (max N₁ N₂)
    refine ⟨N, (le_max_left _ _).trans hN,
      le_of_eq_of_le ?_ (h.trans (hN₂ N ((le_max_right _ _).trans hN)))⟩
    congr 2
    exact filter_congr fun n _ => by by_cases hn : n ∈ Z <;> simp [f, hn]
  refine ⟨fun n => x (n, 0), fun n => y (n, 0), fun u v => ?_⟩
  obtain ⟨⟨n, i⟩, ⟨hc, hn⟩, unique⟩ := h u v
  obtain ⟨hn₁, rfl : i = 0⟩ := (copy _).1 hc
  refine ⟨n, ⟨hn₁, hn⟩, fun m ⟨hm, hm'⟩ => ?_⟩
  exact congrArg Prod.fst (unique (m, 0) ⟨(copy _).2 ⟨hm, rfl⟩, hm'⟩)

end Triangles
