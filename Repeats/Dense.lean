module

public import Repeats.Diameter
public import Repeats.Grid
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Grid points near a point of a triangle

A triangle of side `n` contains, around each of its points, a triangle of side `m ≤ n` whose corner
is a point of the grid of mesh one. So it has `m ^ 2` grid points within `m` of the point.
-/

@[expose] public section

namespace Repeats
namespace Tiling
variable {ι : Type*} {T : Tiling ι} {i : ι} {z : ℝ × ℝ}

theorem exists_gridPts_near (hz : T.Mem i z) {m : ℕ} (hm : m ≤ T.side i)
    (hm' : 2 ≤ m ∨ m = T.side i) : ∃ α β : ℕ, ∀ a b, a < m → b < m →
      gridPt (T.base i) (3 * α + a) (3 * β + b) ∈ T.gridPts i ∧
        size (gridPt (T.base i) (3 * α + a) (3 * β + b) - z) ≤ m := by
  obtain ⟨s, t, r, hs, ht, hr, sum, rfl⟩ := hz
  -- the corner of the small triangle
  obtain ⟨α, β, hα, hβ, le, le'⟩ : ∃ α β : ℕ, (α : ℝ) ≤ s ∧ (β : ℝ) ≤ t ∧ s + t ≤ α + β + m ∧
      α + β + m ≤ T.side i := by
    rcases hm' with h | rfl
    · have fs := Nat.floor_le hs
      have ft := Nat.floor_le ht
      have ls := Nat.lt_floor_add_one s
      have lt := Nat.lt_floor_add_one t
      have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast h
      by_cases c : ⌊s⌋₊ + ⌊t⌋₊ + m ≤ T.side i
      · exact ⟨⌊s⌋₊, ⌊t⌋₊, fs, ft, by linarith, c⟩
      · obtain ⟨α, β, h₁, h₂, h₃⟩ : ∃ α β : ℕ, α ≤ ⌊s⌋₊ ∧ β ≤ ⌊t⌋₊ ∧ α + β + m = T.side i :=
          ⟨min ⌊s⌋₊ (T.side i - m), T.side i - m - min ⌊s⌋₊ (T.side i - m), by omega, by omega,
            by omega⟩
        have h₁' : (α : ℝ) ≤ ⌊s⌋₊ := by exact_mod_cast h₁
        have h₂' : (β : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast h₂
        have h₃' : (α : ℝ) + β + m = T.side i := by exact_mod_cast h₃
        exact ⟨α, β, by linarith, by linarith, by linarith, h₃.le⟩
    · exact ⟨0, 0, by simpa using hs, by simpa using ht, by push_cast; linarith, by omega⟩
  have le'' : (α : ℝ) + β + m ≤ T.side i := by exact_mod_cast le'
  refine ⟨α, β, fun a b ha hb => ⟨gridPt_mem (by omega), ?_⟩⟩
  have ha' : (a : ℝ) + 1 ≤ m := by exact_mod_cast ha
  have hb' : (b : ℝ) + 1 ≤ m := by exact_mod_cast hb
  have ha₀ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb₀ : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  let F : Frame := ⟨(T.base i).v + (α : ℝ) • u (T.base i).d +
    (β : ℝ) • u ((T.base i).d + sg (T.base i).c), (T.base i).d, (T.base i).c⟩
  have c₁ : Covers F m (gridPt (T.base i) (3 * α + a) (3 * β + b)) := by
    refine ⟨(a + 1) / 3, (b + 1) / 3, m - (a + 1) / 3 - (b + 1) / 3, by positivity, by positivity,
      by linarith, by ring, ?_⟩
    simp only [gridPt, F]
    push_cast
    module
  have c₂ : Covers F m ((T.base i).v + s • u (T.base i).d +
      t • u ((T.base i).d + sg (T.base i).c)) := by
    refine ⟨s - α, t - β, m - (s - α) - (t - β), by linarith, by linarith, by linarith, by ring, ?_⟩
    simp only [F]
    module
  exact size_sub_le c₁ c₂

end Tiling
end Repeats
