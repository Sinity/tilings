module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# The maximum principle

A real function on `ℤ × ℤ` that is harmonic on a finite set `D` for the walk with the steps
`(-1, -1)`, `(2, -1)`, `(-1, 2)` is at most its maximum on the places around `D`.
-/

@[expose] public section

namespace Repeats

theorem le_of_harm {f : ℤ → ℤ → ℝ} {D D' : Finset (ℤ × ℤ)} {c : ℝ}
    (nb : ∀ q ∈ D, (q.1 - 1, q.2 - 1) ∈ D' ∧ (q.1 + 2, q.2 - 1) ∈ D' ∧ (q.1 - 1, q.2 + 2) ∈ D')
    (harm : ∀ q ∈ D,
      f (q.1 - 1) (q.2 - 1) + f (q.1 + 2) (q.2 - 1) + f (q.1 - 1) (q.2 + 2) = 3 * f q.1 q.2)
    (bound : ∀ q ∈ D', q ∉ D → f q.1 q.2 ≤ c) : ∀ q ∈ D', f q.1 q.2 ≤ c := by
  classical
  by_contra! h
  obtain ⟨q₀, hq₀, lt₀⟩ := h
  -- a place with the largest value and, among these, with the largest `x`
  obtain ⟨q₁, hq₁, max₁⟩ := D'.exists_max_image (fun q => f q.1 q.2) ⟨q₀, hq₀⟩
  have max₁ : ∀ p ∈ D', f p.1 p.2 ≤ f q₁.1 q₁.2 := max₁
  obtain ⟨q, hq, max₂⟩ := (D'.filter fun q => f q.1 q.2 = f q₁.1 q₁.2).exists_max_image
    (fun q => q.1) ⟨q₁, Finset.mem_filter.2 ⟨hq₁, rfl⟩⟩
  obtain ⟨hq, eq⟩ : q ∈ D' ∧ f q.1 q.2 = f q₁.1 q₁.2 := Finset.mem_filter.1 hq
  have inner : q ∈ D := by
    by_contra hn
    linarith [bound q hq hn, max₁ q₀ hq₀]
  have e := harm q inner
  obtain ⟨m₁, m₂, m₃⟩ := nb q inner
  have e₂ : f (q.1 + 2) (q.2 - 1) = f q₁.1 q₁.2 := by
    linarith [max₁ _ m₁, max₁ _ m₂, max₁ _ m₃]
  have : q.1 + 2 ≤ q.1 := max₂ (q.1 + 2, q.2 - 1) (Finset.mem_filter.2 ⟨m₂, e₂⟩)
  omega

end Repeats
