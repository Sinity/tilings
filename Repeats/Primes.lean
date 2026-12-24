module

public import Mathlib.FieldTheory.Separable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Primes modulo which a polynomial splits

For a squarefree polynomial `F` with integer coefficients there are infinitely many primes `q` such
that `F` divides `X ^ q - X` modulo `q` (`exists_split_prime`). The proof takes an integral
primitive element `θ` of the splitting field: `1 - m θ` is not a unit for some `m`, and modulo a
prime ideal that contains it `θ`, and with it every root of `F`, lies in the prime field.
-/

@[expose] public section

namespace Repeats
open Polynomial NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- An algebraic integer `θ ≠ 0` has a multiple `m θ` such that `1 - m θ` is not a unit. -/
theorem exists_not_isUnit {θ : 𝓞 K} (hθ : θ ≠ 0) :
    ∃ m : ℕ, 1 - m * θ ≠ 0 ∧ ¬IsUnit (1 - m * θ) := by
  by_contra! h
  have hθ' : (θ : K) ≠ 0 := by simpa using hθ
  -- the norm of `1 - m θ` is the value at `m` of a polynomial, up to a constant
  set χ := (Algebra.lmul ℚ K (θ : K)⁻¹).charpoly
  have hχ : 0 < χ.natDegree := by
    rw [LinearMap.charpoly_natDegree]; exact Module.finrank_pos
  have value : ∀ m : ℕ,
      Algebra.norm ℚ (1 - m * θ : K) = Algebra.norm ℚ (-θ : K) * χ.eval (m : ℚ) := by
    intro m
    have : χ.eval (m : ℚ) = Algebra.norm ℚ ((m : K) - (θ : K)⁻¹) := by
      rw [LinearMap.eval_charpoly, Algebra.norm_apply]
      congr 1
      ext x
      simp [Algebra.smul_def]
    rw [this, ← map_mul]
    congr 1
    field_simp
    ring
  have hN : Algebra.norm ℚ (-θ : K) ≠ 0 := by
    rw [Algebra.norm_ne_zero_iff]; exact neg_ne_zero.2 hθ'
  have fin : ∀ c : ℚ, {m : ℕ | χ.eval (m : ℚ) = c}.Finite := by
    intro c
    have hne : χ - C c ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 h0, natDegree_C] at hχ; exact hχ.false
    refine ((χ - C c).rootSet_finite ℚ).preimage (Nat.cast_injective.injOn) |>.subset fun m hm => ?_
    rw [Set.mem_preimage, mem_rootSet_of_ne hne]
    simpa [sub_eq_zero] using hm
  refine Set.infinite_univ ((((fin 0).union (fin (Algebra.norm ℚ (-θ : K))⁻¹)).union
    (fin (-(Algebra.norm ℚ (-θ : K))⁻¹))).subset fun m _ => ?_)
  by_cases h0 : 1 - (m : 𝓞 K) * θ = 0
  · have e := value m
    have h0' : (1 - m * θ : K) = 0 := by simpa using congrArg (algebraMap (𝓞 K) K) h0
    rw [h0', Algebra.norm_zero, eq_comm, mul_eq_zero, or_iff_right hN] at e
    exact .inl (.inl e)
  · have e := NumberField.isUnit_iff_norm.1 (h m h0)
    rw [NumberField.RingOfIntegers.coe_norm] at e
    push_cast at e
    rw [value] at e
    rcases (abs_eq one_pos.le).1 e with e | e
    · exact .inl (.inr (eq_inv_of_mul_eq_one_right e))
    · refine .inr ?_
      have : Algebra.norm ℚ (-θ : K) * -χ.eval (m : ℚ) = 1 := by linear_combination -e
      exact neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_right this)

/-- Divisibility by `F` may be tested in an extension of the prime field. -/
theorem dvd_of_map {k : Type*} [Field k] {q : ℕ} [Fact q.Prime] [CharP k q] {F : ℤ[X]}
    (h : F.map (Int.castRingHom k) ∣ X ^ q - X) :
    F.map (Int.castRingHom (ZMod q)) ∣ X ^ q - X := by
  refine (map_dvd_map' (R := ZMod q) (k := k) (ZMod.castHom dvd_rfl k)).1 ?_
  rw [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom dvd_rfl k).comp _) (Int.castRingHom k)]
  simpa using h

/-- **Schur.** A squarefree polynomial divides `X ^ q - X` modulo arbitrarily large primes `q`. -/
theorem exists_split_prime {F : ℤ[X]} (hF : (F.map (Int.castRingHom ℚ)).Separable) {N : ℤ}
    (hN : N ≠ 0) : ∃ q : ℕ, q.Prime ∧ ¬(q : ℤ) ∣ N ∧
      F.map (Int.castRingHom (ZMod q)) ∣ X ^ q - X := by
  classical
  let K := (F.map (Int.castRingHom ℚ)).SplittingField
  have : CharZero K := algebraRat.charZero K
  have : NumberField K := ⟨⟩
  -- an integral primitive element
  obtain ⟨θ, hθ, gen⟩ : ∃ θ : 𝓞 K, θ ≠ 0 ∧ ∀ x : K, ∃ p : ℚ[X], x = aeval (θ : K) p := by
    obtain ⟨θ, hθ, top⟩ : ∃ θ : K, θ ≠ 0 ∧ IntermediateField.adjoin ℚ {θ} = ⊤ := by
      obtain ⟨θ, top⟩ := Field.exists_primitive_element ℚ K
      by_cases h : θ = 0
      · refine ⟨1, one_ne_zero, ?_⟩
        rw [← top, h, IntermediateField.adjoin_zero, IntermediateField.adjoin_one]
      · exact ⟨θ, h, top⟩
    obtain ⟨y, hy, int⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2
      (Algebra.IsAlgebraic.isAlgebraic θ)).exists_integral_multiple
    have hy' : (y : K) ≠ 0 := by exact_mod_cast hy
    refine ⟨⟨y • θ, int⟩, fun h => ?_, fun x => ?_⟩
    · have := congrArg (algebraMap (𝓞 K) K) h
      simp [hy, hθ] at this
    · have hx : x ∈ (IntermediateField.adjoin ℚ {θ}).toSubalgebra := by rw [top]; trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ), Algebra.adjoin_singleton_eq_range_aeval] at hx
      obtain ⟨p, rfl⟩ := hx
      refine ⟨p.comp (C (y : ℚ)⁻¹ * X), ?_⟩
      rw [aeval_comp]
      congr 2
      simp [zsmul_eq_mul, hy']
  -- every element is a polynomial in `θ` up to a denominator
  have den : ∀ x : K, ∃ D : ℤ, D ≠ 0 ∧ ∃ h : ℤ[X], (D : K) * x = ((aeval θ h : 𝓞 K) : K) := by
    intro x
    obtain ⟨p, rfl⟩ := gen x
    obtain ⟨D, hD, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
    refine ⟨D, nonZeroDivisors.ne_zero hD,
      IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, ?_⟩
    have := congrArg (aeval (θ : K)) e
    rw [aeval_map_algebraMap, map_zsmul, zsmul_eq_mul] at this
    rw [← this, RingOfIntegers.coe_eq_algebraMap, aeval_algebraMap_apply]
  choose D hD h hh using den
  -- separability with integer coefficients
  obtain ⟨δ, hδ, A, B, hAB⟩ : ∃ δ : ℤ, δ ≠ 0 ∧ ∃ A B : ℤ[X], A * F + B * derivative F = C δ := by
    obtain ⟨a, b, hab⟩ := hF
    obtain ⟨d₁, h₁, e₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
    obtain ⟨d₂, h₂, e₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) b
    refine ⟨d₁ * d₂, mul_ne_zero (nonZeroDivisors.ne_zero h₁) (nonZeroDivisors.ne_zero h₂),
      C d₂ * IsLocalization.integerNormalization (nonZeroDivisors ℤ) a,
      C d₁ * IsLocalization.integerNormalization (nonZeroDivisors ℤ) b,
      map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
    rw [algebraMap_int_eq] at e₁ e₂
    simp only [Polynomial.map_add, Polynomial.map_mul, e₁, e₂, ← derivative_map, map_C]
    simp only [zsmul_eq_mul, eq_intCast, map_intCast, Int.cast_mul, C_mul]
    linear_combination ((d₁ : ℚ[X]) * (d₂ : ℚ[X])) * hab
  -- a prime ideal modulo which `θ` lies in the prime field
  set R := (F.map (Int.castRingHom K)).roots
  set Δ : ℤ := N * δ * ∏ x ∈ R.toFinset, D x
  have hΔ : Δ ≠ 0 := mul_ne_zero (mul_ne_zero hN hδ) (Finset.prod_ne_zero_iff.2 fun x _ => hD x)
  obtain ⟨m, hm₀, hm⟩ :=
    exists_not_isUnit (θ := (Δ : 𝓞 K) * θ) (mul_ne_zero (by exact_mod_cast hΔ) hθ)
  obtain ⟨I, hI, hmI⟩ := exists_max_ideal_of_mem_nonunits hm
  let k := 𝓞 K ⧸ I
  let : Field k := Ideal.Quotient.field I
  have : Finite k := Ideal.finiteQuotientOfFreeOfNeBot I fun h => hm₀ (by simpa [h] using hmI)
  let π : 𝓞 K →+* k := Ideal.Quotient.mk I
  let q := ringChar k
  have hq : q.Prime := CharP.char_is_prime k q
  have : Fact q.Prime := ⟨hq⟩
  let : Algebra (ZMod q) k := ZMod.algebra k q
  have hθk : (m : k) * (Δ * π θ) = 1 := by
    have : π (1 - m * (Δ * θ)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hmI
    rw [map_sub, map_one, map_mul, map_mul, map_natCast, map_intCast] at this
    exact (sub_eq_zero.1 this).symm
  have hΔk : (Δ : k) ≠ 0 := fun h => by simp [h] at hθk
  have ne : ∀ z : ℤ, z ∣ Δ → (z : k) ≠ 0 := by
    rintro z ⟨w, hw⟩ hz
    rw [hw, Int.cast_mul, hz, zero_mul] at hΔk
    exact hΔk rfl
  have hNk := ne N ⟨δ * ∏ x ∈ R.toFinset, D x, by simp only [Δ]; ring⟩
  have hδk := ne δ ⟨N * ∏ x ∈ R.toFinset, D x, by simp only [Δ]; ring⟩
  have hDk : ∀ x ∈ R, (D x : k) ≠ 0 := fun x hx =>
    ne _ ((Finset.dvd_prod_of_mem D (Multiset.mem_toFinset.2 hx)).mul_left _)
  -- the elements of the prime field
  let φ := frobenius k q
  have hφ : ∀ z : ℤ, φ z = z := fun z => map_intCast φ z
  have hφθ : φ (π θ) = π θ := by
    have h₁ := congrArg φ hθk
    rw [map_mul, map_mul, hφ, map_natCast, map_one, ← hθk] at h₁
    have hm' : (m : k) ≠ 0 := fun h => by simp [h] at hθk
    exact mul_left_cancel₀ hΔk (mul_left_cancel₀ hm' h₁)
  have hφh : ∀ p : ℤ[X], φ (π (aeval θ p)) = π (aeval θ p) := by
    intro p
    have e : π (aeval θ p) = p.eval₂ (Int.castRingHom k) (π θ) := by
      rw [aeval_def, hom_eval₂]; congr 1
    rw [e, hom_eval₂, hφθ]
    congr 1
    exact RingHom.ext_int _ _
  -- the factors of `F` modulo the prime ideal
  set G := F.map (Int.castRingHom k)
  have factor : C (((R.map D).prod : ℤ) : k) * G =
      C (F.leadingCoeff : k) * (R.map fun x => C (D x : k) * X - C (π (aeval θ (h x)))).prod := by
    have e : C (((R.map D).prod : ℤ) : 𝓞 K) * F.map (Int.castRingHom (𝓞 K)) =
        C (F.leadingCoeff : 𝓞 K) *
          (R.map fun x => C (D x : 𝓞 K) * X - C (aeval θ (h x))).prod := by
      apply map_injective (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
      have hs : (F.map (Int.castRingHom K)).Splits := by
        have := SplittingField.splits (F.map (Int.castRingHom ℚ))
        rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ K).comp _) (Int.castRingHom K)]
          at this
      have hc : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) = Int.castRingHom K :=
        RingHom.ext_int _ _
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_map, hc, map_C, map_C,
        Polynomial.map_multiset_prod, Multiset.map_map, hs.eq_prod_roots,
        leadingCoeff_map_of_injective (RingHom.injective_int _)]
      have : (R.map ((Polynomial.map (algebraMap (𝓞 K) K)) ∘
          fun x => C (D x : 𝓞 K) * X - C (aeval θ (h x)))) =
          R.map fun x => C (D x : K) * (X - C x) := by
        refine Multiset.map_congr rfl fun x _ => ?_
        have := hh x
        rw [RingOfIntegers.coe_eq_algebraMap] at this
        simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_mul, map_X,
          Polynomial.map_intCast, map_C, map_intCast, ← this, C_mul]
        ring
      rw [this, Multiset.prod_map_mul]
      simp only [map_intCast, eq_intCast, Int.cast_multiset_prod, map_multiset_prod,
        Multiset.map_map, Function.comp_def]
      ring
    have := congrArg (Polynomial.map π) e
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_map,
      RingHom.ext_int (π.comp _) (Int.castRingHom k), Polynomial.map_multiset_prod,
      Multiset.map_map, map_C, map_C, map_intCast, map_intCast] at this
    simpa [Function.comp_def, G, -Int.cast_multiset_prod] using this
  have hprod : (((R.map D).prod : ℤ) : k) ≠ 0 := by
    rw [Int.cast_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h0
    exact hDk x hx e
  have hsep : G.Separable := by
    have := congrArg (Polynomial.map (Int.castRingHom k)) hAB
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, map_C,
      eq_intCast] at this
    refine ⟨C (δ : k)⁻¹ * A.map (Int.castRingHom k), C (δ : k)⁻¹ * B.map (Int.castRingHom k), ?_⟩
    have e : C (δ : k)⁻¹ * C (δ : k) = 1 := by rw [← C_mul, inv_mul_cancel₀ hδk, C_1]
    linear_combination C (δ : k)⁻¹ * this + e
  have hG : G = C ((((R.map D).prod : ℤ) : k)⁻¹ * F.leadingCoeff) *
      (R.map fun x => C (D x : k) * X - C (π (aeval θ (h x)))).prod := by
    rw [C_mul, mul_assoc, ← factor, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hprod, C_1, one_mul]
  have hsplit : G.Splits := by
    rw [hG]
    refine Splits.C_mul (Splits.multisetProd fun f hf => ?_) _
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hf
    have := natDegree_linear_le (a := (D x : k)) (b := -π (aeval θ (h x)))
    exact Splits.of_natDegree_le_one (by rwa [C_neg, ← sub_eq_add_neg] at this)
  have hroots : G ∣ X ^ q - X := by
    refine hsplit.dvd_of_roots_le_roots hsep.ne_zero
      ((Multiset.le_iff_subset (nodup_roots hsep)).2 fun y hy => ?_)
    have hy₀ : eval y (R.map fun x => C (D x : k) * X - C (π (aeval θ (h x)))).prod = 0 := by
      have := congrArg (eval y) factor
      rw [eval_mul, (mem_roots'.1 hy).2.eq_zero, mul_zero, eval_mul, eval_C, eq_comm,
        mul_eq_zero] at this
      refine this.resolve_left fun h0 => hsep.ne_zero ?_
      rw [hG, h0, mul_zero, C_0, zero_mul]
    rw [eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hy₀
    obtain ⟨x, hx, e⟩ := hy₀
    have e' : (D x : k) * y = π (aeval θ (h x)) := by simpa [sub_eq_zero] using e
    have hy' : φ y = y := by
      refine mul_left_cancel₀ (hDk x hx) ?_
      rw [e', ← hφ, ← map_mul, e', hφh]
    rw [mem_roots (X_pow_sub_X_ne_zero hq.one_lt)]
    simpa [IsRoot, sub_eq_zero] using (show y ^ q = y from hy')
  refine ⟨q, hq, fun hd => hNk ((CharP.intCast_eq_zero_iff k q N).2 hd), dvd_of_map hroots⟩

end Repeats
