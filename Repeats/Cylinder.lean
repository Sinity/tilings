module

public import Repeats.Orbits
public import Repeats.Sparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The cylinder

If almost all triangles have flags in finitely many orbits of `P` whose ends are permuted by `Q`,
then the sides along each end satisfy a linear recurrence with a squarefree polynomial, and so the
sides that occur have density zero.
-/

@[expose] public section

namespace Repeats
open Polynomial

/-- Repeating `v ↦ -(1 + shift) v` until the result is a shift of the first sequence. -/
theorem sparse_of_steps {v : ℕ → ℕ → ℤ} {N : ℕ} (hN : N ≠ 0) (l : ℤ)
    (step : ∀ k < N, ∀ m, v (k + 1) m = -v k m - v k (m + 1))
    (last : ∀ m n : ℕ, (n : ℤ) = m + l → v N m = v 0 n) : Sparse {n | ∃ m, n = (v 0 m).natAbs} := by
  let L : ℤ[X] → ℕ → ℤ := fun G m => G.sum fun i c => c * v 0 (m + i)
  have add : ∀ G H m, L (G + H) m = L G m + L H m := fun G H m =>
    sum_add_index _ _ _ (by simp) (by simp [add_mul])
  have mon : ∀ n c m, L (monomial n c) m = c * v 0 (m + n) := fun n c m =>
    sum_monomial_index _ _ (by simp)
  have neg : ∀ G m, L (-G) m = -L G m := fun G m => by
    have := add G (-G) m
    rw [add_neg_cancel] at this
    have h0 : L 0 m = 0 := sum_zero_index _
    linarith
  have shift : ∀ G j m, L (G * X ^ j) m = L G (m + j) := by
    intro G j m
    induction G using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, add, add, hp, hq]
    | monomial n a => rw [monomial_mul_X_pow, mon, mon, add_right_comm, add_assoc m n j]
  have iter : ∀ k ≤ N, ∀ m, L ((-1) ^ k * (1 + X) ^ k) m = v k m := by
    intro k
    induction k with
    | zero =>
      intro _ m
      have := mon 0 1 m
      simpa using this
    | succ k ih =>
      intro hk m
      have e : ((-1) ^ (k + 1) * (1 + X) ^ (k + 1) : ℤ[X]) =
          -((-1) ^ k * (1 + X) ^ k) + -((-1) ^ k * (1 + X) ^ k * X ^ 1) := by ring
      rw [e, add, neg, neg, shift, ih (by omega), ih (by omega), step k (by omega)]
      ring
  obtain ⟨a, b, hab, hl⟩ : ∃ a b : ℕ, (a = 0 ∨ b = 0) ∧ l = b - a := by
    obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
    · exact ⟨0, n, .inl rfl, by simp⟩
    · exact ⟨n, 0, .inr rfl, by simp⟩
  refine Recurrent.sparse (F := (-1) ^ N * (1 + X) ^ N * X ^ a - X ^ b) (fun m => ?_)
    (separable_cyl hN hab)
  change L _ m = 0
  rw [sub_eq_add_neg, add, neg, shift, iter N le_rfl, ← monomial_one_right_eq_X_pow, mon, one_mul,
    last (m + a) (m + b) (by rw [hl]; push_cast; ring), add_neg_cancel]

namespace Tiling
open Flags
variable {ι : Type*} {T : Tiling ι}

/-- In the first case the sides that occur have density zero. -/
theorem Cylinder.sparse (h : T.Cylinder) (fin : {F | T.Final F}.Finite) :
    Sparse {n | ∃ i, T.side i = n} := by
  obtain ⟨Z, hZ, hrest, h⟩ := h
  have finC := T.finite_not_clean fin
  have comm := comm_dir (T := T) (.inl rfl)
  have ends : ∀ z ∈ Z, Sparse {n | ∃ m : ℤ, T.side ((T.P ^ m) z).tile = n} := by
    intro z hz
    obtain ⟨hi, ⟨N, hN, l, M, hM⟩, N', hN', l', M', hM'⟩ := h z hz
    -- outside a bounded part everything is clean
    have fin' : ∀ N : ℕ, (⋃ k ∈ Set.Iio N, {F : T.Flags | ¬T.Clean ((T.Q ^ k) F)}).Finite :=
      fun N => (Set.finite_Iio N).biUnion fun k _ =>
        finC.preimage (f := (T.Q ^ k)) (T.Q ^ k).injective.injOn
    have fin₂ : ∀ N, {m : ℤ | ∃ k < N, ¬T.Clean ((T.Q ^ k) ((T.P ^ m) z))}.Finite := fun N => by
      refine ((fin' N).preimage (f := fun m : ℤ => (T.P ^ m) z) hi.injective.injOn).subset ?_
      rintro m ⟨k, hk, hc⟩
      exact Set.mem_biUnion hk hc
    obtain ⟨M₁, hM₁⟩ := (fin₂ N).bddAbove
    obtain ⟨M₂, hM₂⟩ := (fin₂ N').bddBelow
    have next : ∀ (k : ℕ) (m : ℤ), (∀ j < k + 1, T.Clean ((T.Q ^ j) ((T.P ^ m) z))) →
        ((T.Q ^ (k + 1)) ((T.P ^ m) z)).a =
          -((T.Q ^ k) ((T.P ^ m) z)).a - ((T.Q ^ k) ((T.P ^ (m + 1)) z)).a := by
      intro k m hc
      have e : (T.Q ^ k) ((T.P ^ (m + 1)) z) = T.P ((T.Q ^ k) ((T.P ^ m) z)) := by
        have : ∀ j ≤ k, (T.Q ^ j) (T.P ((T.P ^ m) z)) = T.P ((T.Q ^ j) ((T.P ^ m) z)) := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            intro hj
            rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), ← comm _ (hc j (by omega)),
              Equiv.Perm.mul_apply]
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, this k le_rfl]
      have := a_sum (hc k (by omega))
      rw [pow_succ', Equiv.Perm.mul_apply, e]
      linarith
    have s₁ := sparse_of_steps hN.ne' l
      (v := fun k m => ((T.Q ^ k) ((T.P ^ (max M (M₁ + 1) + m)) z)).a)
      (fun k hk m => by
        rw [next k _ fun j hj => ?_]
        · push_cast; rw [add_assoc]
        · by_contra hc
          have := hM₁ ⟨j, by omega, hc⟩
          omega)
      (fun m n hmn => by
        rw [hM _ (by omega), hmn]; simp [add_assoc])
    have s₂ := sparse_of_steps hN'.ne' (N' - l')
      (v := fun k m => ((T.Q ^ k) ((T.P ^ (min M' (M₂ - 1) - m - k)) z)).a)
      (fun k hk m => by
        rw [next k _ fun j hj => ?_]
        · push_cast
          rw [show min M' (M₂ - 1) - m - (k + 1) = min M' (M₂ - 1) - (m + 1) - k by ring,
            show min M' (M₂ - 1) - (m + 1) - k + 1 = min M' (M₂ - 1) - m - k by ring]
          ring
        · by_contra hc
          have := hM₂ ⟨j, by omega, hc⟩
          omega)
      (fun m n hmn => by
        rw [hM' _ (by omega), hmn]
        simp only [pow_zero, Equiv.Perm.one_apply, Nat.cast_zero]
        congr 3; ring)
    refine ((s₁.union s₂).union (sparse_of_finite ((Set.finite_Icc (min M' (M₂ - 1))
      (max M (M₁ + 1))).image fun m : ℤ => T.side ((T.P ^ m) z).tile))).mono ?_
    rintro _ ⟨m, rfl⟩
    by_cases h₁ : max M (M₁ + 1) ≤ m
    · obtain ⟨n, rfl⟩ := Int.le.dest h₁
      exact .inl (.inl ⟨n, by rw [← natAbs_a]; rfl⟩)
    by_cases h₂ : m ≤ min M' (M₂ - 1)
    · obtain ⟨n, hn⟩ := Int.le.dest h₂
      refine .inl (.inr ⟨n, ?_⟩)
      rw [← natAbs_a, ← hn]
      simp
    · exact .inr ⟨m, ⟨by omega, by omega⟩, rfl⟩
  refine ((Sparse.biUnion hZ ends).union (sparse_of_finite (hrest.image T.side))).mono ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : ∀ z ∈ Z, ∀ m : ℤ, ((T.P ^ m) z).tile ≠ i
  · exact .inr ⟨i, hi, rfl⟩
  · push Not at hi
    obtain ⟨z, hz, m, rfl⟩ := hi
    exact .inl (Set.mem_biUnion hz ⟨m, rfl⟩)

end Tiling
end Repeats
