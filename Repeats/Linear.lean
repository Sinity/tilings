module

public import Repeats.Cone
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The half-plane: the second power of `1 + E + E²` does not kill the rows of a sector

Assume that every side is used by at most `M` triangles. Then at most `3 M N` places of the
half-plane have sides up to `N` (`card_le_of_side_le`). So the sides on a cone are not bounded by a
linear function of the place (`false_of_linear`), which they are if the second power of
`1 + E + E²` kills the rows of a sector (`Kills.false_of_two`).
-/

@[expose] public section

namespace Repeats
namespace Tiling
namespace HalfPlane
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

/-- At most `3 M N` places have sides up to `N`. -/
theorem card_le_of_side_le {M N : ℕ}
    (bound : ∀ n, {i | T.side i = n}.Finite ∧ {i | T.side i = n}.ncard ≤ M)
    (A : Finset (ℤ × ℤ)) (deep : ∀ q ∈ A, 0 ≤ H.depth q.2)
    (small : ∀ q ∈ A, T.side (H.pos q.1 q.2).tile ≤ N) : A.card ≤ 3 * M * N := by
  classical
  have fib : ∀ n ∈ Finset.Icc 1 N,
      (A.filter fun q => T.side (H.pos q.1 q.2).tile = n).card ≤ 3 * M := by
    intro n _
    obtain ⟨fin, le⟩ := H.ncard_places_le (bound n).1
    have sub : ((A.filter fun q => T.side (H.pos q.1 q.2).tile = n : Finset (ℤ × ℤ)) :
        Set (ℤ × ℤ)) ⊆ H.places n := by
      intro q hq
      obtain ⟨hA, hn⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      exact ⟨deep q hA, hn⟩
    have := Set.ncard_le_ncard sub fin
    rw [Set.ncard_coe_finset] at this
    exact this.trans (le.trans (Nat.mul_le_mul_left 3 (bound n).2))
  have := Finset.card_le_mul_card_image_of_maps_to (s := A) (t := Finset.Icc 1 N)
    (f := fun q => T.side (H.pos q.1 q.2).tile)
    (fun q hq => Finset.mem_Icc.2 ⟨T.one_le _, small q hq⟩) (3 * M) fib
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at this

theorem cone_injective (q : ℤ × ℤ) {P R P' R' : ℕ} (h : H.cone q P R = H.cone q P' R') :
    P = P' ∧ R = R' := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  unfold cone up at h₁ h₂
  split_ifs at h₁ h₂ <;> dsimp only at h₁ h₂ <;> omega

theorem natAbs_affine_le (a b c : ℤ) {n P R : ℕ} (hP : P < n) (hR : R < n) :
    (a + P * b + R * c).natAbs ≤ (a.natAbs + b.natAbs + c.natAbs) * n := by
  calc (a + P * b + R * c).natAbs ≤ a.natAbs + P * b.natAbs + R * c.natAbs := by
        refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ((Int.natAbs_add_le _ _).trans ?_) ?_)
        · rw [Int.natAbs_mul, Int.natAbs_natCast]
        · rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ a.natAbs * n + n * b.natAbs + n * c.natAbs :=
        Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
          (Nat.mul_le_mul_right _ hP.le)) (Nat.mul_le_mul_right _ hR.le)
    _ = (a.natAbs + b.natAbs + c.natAbs) * n := by ring

/-- **The sides on a cone are not bounded by a linear function.** -/
theorem false_of_linear {M C : ℕ}
    (bound : ∀ n, {i | T.side i = n}.Finite ∧ {i | T.side i = n}.ncard ≤ M) (q : ℤ × ℤ)
    (hq : 0 ≤ H.depth q.2)
    (h : ∀ n P R : ℕ, P < n → R < n → (H.val (H.cone q P R).1 (H.cone q P R).2).natAbs ≤ C * n) :
    False := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = 3 * M * C + 1 := ⟨_, rfl⟩
  have inj : Function.Injective fun z : ℕ × ℕ => H.cone q z.1 z.2 := fun z z' e =>
    Prod.ext (H.cone_injective q e).1 (H.cone_injective q e).2
  have le := H.card_le_of_side_le bound (N := C * n)
    ((Finset.range n ×ˢ Finset.range n).image fun z : ℕ × ℕ => H.cone q z.1 z.2)
    (fun p hp => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hp
      have := H.depth_cone q z.1 z.2
      omega)
    fun p hp => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hz
      rw [← natAbs_a]
      exact h n z.1 z.2 hz.1 hz.2
  rw [Finset.card_image_of_injective _ inj, Finset.card_product, Finset.card_range,
    show 3 * M * (C * n) = 3 * M * C * n by ring] at le
  have := Nat.le_of_mul_le_mul_right le (by omega)
  omega

variable {H} in
theorem Kills.mono {k s d₁ d₂ : ℕ} (zero : H.Kills k s d₁) (h : d₁ ≤ d₂) : H.Kills k s d₂ :=
  fun x y hy hx => zero x y (le_trans (by exact_mod_cast h) hy) hx

variable {H} in
/-- **The second power of `1 + E + E²` does not kill the rows of a sector.** -/
theorem Kills.false_of_two {s d₁ M : ℕ} (hs : 2 ≤ s) (zero : H.Kills 2 s d₁)
    (bound : ∀ n, {i | T.side i = n}.Finite ∧ {i | T.side i = n}.ncard ≤ M) : False := by
  obtain ⟨β, cls⟩ := (zero.mono (Nat.le_add_right d₁ 2)).exists_class hs (Nat.le_add_left 2 d₁)
  obtain ⟨q, hq⟩ : ∃ q : ℤ × ℤ, q = (0, H.depth ((d₁ + 2 : ℕ) : ℤ)) := ⟨_, rfl⟩
  have dq : H.depth q.2 = (d₁ + 2 : ℕ) := by
    rw [hq]
    exact H.depth_depth _
  have wide : (2 : ℤ) * 2 ≤ s * ((d₁ + 2 : ℕ) : ℤ) :=
    mul_le_mul (by exact_mod_cast hs) (by push_cast; omega) (by norm_num) (Int.natCast_nonneg _)
  have top := cls.top hs (by omega) 1 le_rfl q dq.ge (by
    rw [dq, hq, abs_zero]
    push_cast at wide ⊢
    omega)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℤ, τ = fun j : ℕ => (-H.up) ^ 1 * β (q.1 + 2 * q.2 + j) := ⟨_, rfl⟩
  rw [← hτ] at top
  refine H.false_of_linear bound q (by rw [dq]; positivity)
    (C := (H.val (H.cone q 0 0).1 (H.cone q 0 0).2).natAbs + (τ 0).natAbs + (τ 1).natAbs)
    fun n P R hP hR => ?_
  have e : H.val (H.cone q P R).1 (H.cone q P R).2 =
      H.val (H.cone q 0 0).1 (H.cone q 0 0).2 + P * τ 0 + R * τ 1 := by
    simpa only [nsmul_eq_mul, Nat.sub_self, Function.iterate_zero, id_eq] using top.eq_one P R
  rw [e]
  exact natAbs_affine_le _ _ _ hP hR

end HalfPlane
end Tiling
end Repeats
