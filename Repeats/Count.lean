module

public import Repeats.Lattice
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Counting grid points

A square of radius `R` contains at most `(6 R + 1) ^ 2` points of a lattice of mesh `1 / 3`.
-/

@[expose] public section

namespace Repeats
namespace Tiling

theorem card_le_of_near (G : Finset (ℝ × ℝ)) (p₀ c : ℝ × ℝ) (R : ℕ)
    (grid : ∀ g ∈ G, (3 : ℝ) • (g - p₀) ∈ lattice)
    (near : ∀ g ∈ G, |g.1 - c.1| ≤ R ∧ |g.2 - c.2| ≤ R) : G.card ≤ (6 * R + 1) ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = ⌈3 * (c.1 - p₀.1) - 3 * R⌉ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = ⌈3 * (c.2 - p₀.2) - 3 * R⌉ := ⟨_, rfl⟩
  have ha' : 3 * (c.1 - p₀.1) - 3 * R ≤ a := ha ▸ Int.le_ceil _
  have hb' : 3 * (c.2 - p₀.2) - 3 * R ≤ b := hb ▸ Int.le_ceil _
  have key : ∀ g ∈ G, ∃ m n : ℤ, 3 * (g.1 - p₀.1) = m ∧ 3 * (g.2 - p₀.2) = n ∧
      a ≤ m ∧ m ≤ a + 6 * R ∧ b ≤ n ∧ n ≤ b + 6 * R := by
    intro g hg
    obtain ⟨m, n, e⟩ := mem_lattice_iff.1 (grid g hg)
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at e₁ e₂
    obtain ⟨n₁, n₂⟩ := near g hg
    rw [abs_le] at n₁ n₂
    have m₁ : (m : ℝ) ≤ ((a + 6 * R : ℤ) : ℝ) := by
      push_cast
      linarith
    have m₂ : (n : ℝ) ≤ ((b + 6 * R : ℤ) : ℝ) := by
      push_cast
      linarith
    exact ⟨m, n, e₁, e₂, ha ▸ Int.ceil_le.2 (by linarith), by exact_mod_cast m₁,
      hb ▸ Int.ceil_le.2 (by linarith), by exact_mod_cast m₂⟩
  choose! m n hm using key
  have inj : Set.InjOn (fun g => (m g, n g)) (G : Set (ℝ × ℝ)) := by
    intro g hg g' hg' e
    have e₁ : m g = m g' := congrArg Prod.fst e
    have e₂ : n g = n g' := congrArg Prod.snd e
    obtain ⟨h₁, h₂, -⟩ := hm g hg
    obtain ⟨h₁', h₂', -⟩ := hm g' hg'
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact Prod.ext (by linarith) (by linarith)
  have maps : Set.MapsTo (fun g => (m g, n g)) (G : Set (ℝ × ℝ))
      (Finset.Icc a (a + 6 * R) ×ˢ Finset.Icc b (b + 6 * R) : Finset (ℤ × ℤ)) := fun g hg =>
    Finset.mem_coe.2 (Finset.mk_mem_product
      (Finset.mem_Icc.2 ⟨(hm g hg).2.2.1, (hm g hg).2.2.2.1⟩)
      (Finset.mem_Icc.2 ⟨(hm g hg).2.2.2.2.1, (hm g hg).2.2.2.2.2⟩))
  have card := Finset.card_le_card_of_injOn _ maps inj
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc,
    show (a + 6 * (R : ℤ) + 1 - a).toNat = 6 * R + 1 by omega,
    show (b + 6 * (R : ℤ) + 1 - b).toNat = 6 * R + 1 by omega, ← sq] at card
  exact card

end Tiling
end Repeats
