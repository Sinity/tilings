module

public import Triangles.Factors
public import Triangles.Missing

/-!
# The sides that occur once can have positive upper density
-/

@[expose] public section

namespace Triangles
open Finset

open scoped Classical in
/-- **Theorem 4.** The plane can be tiled by equilateral triangles with sides `1, 2, 3, …` so that
every side occurs once or twice, and for infinitely many `N` at least `N / 69` of the sides up to
`N` occur once. The sides in `U` point up, those in `D` point down. -/
theorem exists_dense_tiling : ∃ (U D : Set ℕ) (p q : ℕ → ℂ), U ∪ D = {n | 1 ≤ n} ∧ Tiling U D p q ∧
    ∀ N₀ : ℕ, ∃ N ≥ N₀, N ≤ 69 * #{n ∈ Icc 1 N | ¬(n ∈ U ∧ n ∈ D)} := by
  obtain ⟨x, y, h⟩ := exists_square_tiling missing missing_rare
  obtain ⟨p, q, hpq⟩ := exists_grid (fun _ => factors_pos) side_eq fun u v =>
    (existsUnique_congr fun n => and_congr_left fun _ => and_congr_right fun _ =>
      ⟨fun hn c hc a ha h65 e => hn ⟨c, hc, a, ha, h65, e⟩,
        fun hn ⟨c, hc, a, ha, h65, e⟩ => hn c hc a ha h65 e⟩).1 (h u v)
  obtain ⟨U, hU⟩ : ∃ U : Set ℕ, ∀ n, n ∈ U ↔ 1 ≤ n ∧ ∀ c ∈ factors, n ≠ c * 65 :=
    ⟨{n | _}, fun _ => Iff.rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Set ℕ, ∀ n, n ∈ D ↔ 1 ≤ n ∧ ∀ c ∈ factors, n ≠ c * 32 ∧ n ≠ c * 33 :=
    ⟨{n | _}, fun _ => Iff.rfl⟩
  refine ⟨U, D, _, _, ?_, Tiling.of_grid (p := p) (q := q) (fun n h => ((hU n).1 h).1)
    (fun n h => ((hD n).1 h).1) (by simpa only [hU, hD] using hpq), fun N₀ => ?_⟩
  · ext n
    refine ⟨fun h => h.elim (fun h => ((hU n).1 h).1) fun h => ((hD n).1 h).1, fun hn => ?_⟩
    by_cases h65 : ∃ c ∈ factors, n = c * 65
    · obtain ⟨c, hc, rfl⟩ := h65
      refine .inr ((hD _).2 ⟨hn, fun c' hc' => ⟨fun e => ?_, fun e => ?_⟩⟩)
      · exact absurd (side_eq c hc c' hc' 65 (by decide) 32 (by decide) e) (by norm_num)
      · exact absurd (side_eq c hc c' hc' 65 (by decide) 33 (by decide) e) (by norm_num)
    · exact .inl ((hU n).2 ⟨hn, fun c hc e => h65 ⟨c, hc, e⟩⟩)
  · obtain ⟨N, hN, count⟩ := once_frequent N₀
    refine ⟨N, hN, count.trans (Nat.mul_le_mul_left _ (card_le_card fun n hn => ?_))⟩
    obtain ⟨hn, c, hc, e⟩ := mem_filter.1 hn
    refine mem_filter.2 ⟨hn, fun ⟨h₁, h₂⟩ => ?_⟩
    obtain e | e | e := e
    exacts [(((hD n).1 h₂).2 c hc).1 e, (((hD n).1 h₂).2 c hc).2 e, ((hU n).1 h₁).2 c hc e]

end Triangles
