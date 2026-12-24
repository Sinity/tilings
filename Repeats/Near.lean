module

public import Repeats.Half

/-!
# The half-plane: triangles that touch

A product of `n` factors `s`, `t` and their inverses moves a flag of the half-plane to a turn of a
flag at most `n` places away. So triangles that touch have flags at places near each other.
-/

@[expose] public section

namespace Repeats
namespace Tiling
namespace HalfPlane
open Flags
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

theorem word_pos (n : ℕ) : ∀ g ∈ T.words n, ∀ x y : ℤ, (∀ b, |b - y| ≤ n → 1 ≤ H.depth b) →
    ∃ x' y', |x' - x| ≤ n ∧ |y' - y| ≤ n ∧ (g (H.pos x y) = H.pos x' y' ∨
      g (H.pos x y) = T.s (H.pos x' y') ∨ g (H.pos x y) = T.s⁻¹ (H.pos x' y')) := by
  induction n with
  | zero =>
    intro g hg x y _
    obtain rfl : g = 1 := hg
    exact ⟨x, y, by simp, by simp, Or.inl rfl⟩
  | succ n ih =>
    intro g hg x y deep
    obtain ⟨c, hc, g', hg', rfl⟩ := hg
    obtain ⟨x', y', hx, hy, e⟩ := ih g' hg' x y fun b hb => deep b (hb.trans (by omega))
    rw [abs_le] at hx hy
    have d₀ : 1 ≤ H.depth y' := deep _ (abs_le.2 ⟨by omega, by omega⟩)
    have d₁ : 1 ≤ H.depth (y' - 1) := deep _ (abs_le.2 ⟨by omega, by omega⟩)
    have out : ∀ a b : ℤ, -1 ≤ a - x' → a - x' ≤ 1 → -1 ≤ b - y' → b - y' ≤ 1 → ∀ G,
        (G = H.pos a b ∨ G = T.s (H.pos a b) ∨ G = T.s⁻¹ (H.pos a b)) →
        ∃ x'' y'', |x'' - x| ≤ (n + 1 : ℕ) ∧ |y'' - y| ≤ (n + 1 : ℕ) ∧ (G = H.pos x'' y'' ∨
          G = T.s (H.pos x'' y'') ∨ G = T.s⁻¹ (H.pos x'' y'')) :=
      fun a b _ _ _ _ G hG =>
        ⟨a, b, abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩, hG⟩
    rw [Equiv.Perm.mul_apply]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact out x' y' (by omega) (by omega) (by omega) (by omega) _ e
    · rcases e with e | e | e <;> rw [e]
      · exact out x' y' (by omega) (by omega) (by omega) (by omega) _ (Or.inr (Or.inl rfl))
      · exact out x' y' (by omega) (by omega) (by omega) (by omega) _ (Or.inr (Or.inr rfl))
      · exact out x' y' (by omega) (by omega) (by omega) (by omega) _ (Or.inl (by simp))
    · rcases e with e | e | e <;> rw [e]
      · exact out x' y' (by omega) (by omega) (by omega) (by omega) _ (Or.inr (Or.inr rfl))
      · exact out x' y' (by omega) (by omega) (by omega) (by omega) _ (Or.inl (by simp))
      · exact out x' y' (by omega) (by omega) (by omega) (by omega) _
          (Or.inr (Or.inl (Equiv.Perm.inv_eq_iff_eq.2 (s_inv_eq _))))
    · rcases e with e | e | e <;> rw [e]
      · exact out (x' + 1) y' (by omega) (by omega) (by omega) (by omega) _
          (Or.inr (Or.inr (by rw [t_eq, H.P_pos])))
      · exact out (x' - 1) (y' + 1) (by omega) (by omega) (by omega) (by omega) _
          (Or.inl (by rw [t_s (H.clean_pos _ _), H.Q_pos d₀, H.P_inv_pos]))
      · exact out x' (y' - 1) (by omega) (by omega) (by omega) (by omega) _
          (Or.inr (Or.inl (by rw [t_s_inv, H.Q_inv_pos d₁])))
    · rcases e with e | e | e <;> rw [e]
      · exact out (x' + 1) (y' - 1) (by omega) (by omega) (by omega) (by omega) _
          (Or.inr (Or.inl (by
            rw [Equiv.Perm.inv_eq_iff_eq, t_s (H.clean_pos _ _), H.Q_pos d₁, sub_add_cancel,
              H.P_inv_pos, add_sub_cancel_right])))
      · exact out x' (y' + 1) (by omega) (by omega) (by omega) (by omega) _
          (Or.inr (Or.inr (by
            rw [Equiv.Perm.inv_eq_iff_eq, t_s_inv,
              H.Q_inv_pos (y := y' + 1) (by rwa [add_sub_cancel_right]), add_sub_cancel_right])))
      · exact out (x' - 1) y' (by omega) (by omega) (by omega) (by omega) _
          (Or.inl (by rw [Equiv.Perm.inv_eq_iff_eq, t_eq, H.P_pos, sub_add_cancel]))

/-- **Triangles that touch are at places near each other.** -/
theorem exists_near {x y : ℤ} {j : ι} {p : ℝ × ℝ} (deep : ∀ b, |b - y| ≤ 8 → 1 ≤ H.depth b)
    (hi : T.Mem (H.pos x y).tile p) (hj : T.Mem j p) :
    ∃ x' y', |x' - x| ≤ 8 ∧ |y' - y| ≤ 8 ∧ (H.pos x' y').tile = j := by
  obtain ⟨g, hg, rfl⟩ := exists_word (H.clean_pos x y) hi hj
  obtain ⟨x', y', hx, hy, e⟩ := H.word_pos 8 g hg x y fun b hb => deep b (by exact_mod_cast hb)
  refine ⟨x', y', by exact_mod_cast hx, by exact_mod_cast hy, ?_⟩
  rcases e with e | e | e
  · rw [e]
  · rw [e, tile_s]
  · rw [e, s_inv_eq, tile_s, tile_s]

end HalfPlane
end Tiling
end Repeats
