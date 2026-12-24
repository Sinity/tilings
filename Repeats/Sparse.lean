module

public import Repeats.Primes
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The values of certain recurrent sequences have density zero

Let `u` be a sequence of integers with `∑ cᵢ u (m + i) = 0`, where the polynomial `∑ cᵢ Xⁱ` is
squarefree. Modulo a prime `q` at which it splits, `u` has the period `q - 1`. For `t` such primes
with product `Q` the common period is at most `Q / 2 ^ (t - 1)`, so `u` takes few values modulo `Q`
and the set of its values has density zero (`Recurrent.sparse`).

The polynomials we need are `± (1 + X) ^ N X ^ a - X ^ b`; they are squarefree (`separable_cyl`).
-/

@[expose] public section

namespace Repeats
open Polynomial Filter

/-! ### Sets of density zero -/

/-- A set of natural numbers of density zero. -/
def Sparse (S : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ((S ∩ Set.Icc 1 N).ncard : ℝ) ≤ ε * N

theorem Sparse.mono {S S' : Set ℕ} (h : Sparse S') (hS : S ⊆ S') : Sparse S := by
  intro ε hε
  obtain ⟨N₀, hN⟩ := h ε hε
  refine ⟨N₀, fun N hN' => le_trans ?_ (hN N hN')⟩
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hS)
    ((Set.finite_Icc 1 N).inter_of_right _)

theorem Sparse.union {S S' : Set ℕ} (h : Sparse S) (h' : Sparse S') : Sparse (S ∪ S') := by
  intro ε hε
  obtain ⟨N₀, hN⟩ := h (ε / 2) (by linarith)
  obtain ⟨N₁, hN'⟩ := h' (ε / 2) (by linarith)
  refine ⟨max N₀ N₁, fun N hm => ?_⟩
  have h₁ := hN N ((le_max_left _ _).trans hm)
  have h₂ := hN' N ((le_max_right _ _).trans hm)
  have h₃ : (((S ∪ S') ∩ Set.Icc 1 N).ncard : ℝ) ≤
      (S ∩ Set.Icc 1 N).ncard + (S' ∩ Set.Icc 1 N).ncard := by
    rw [Set.union_inter_distrib_right]
    exact_mod_cast Set.ncard_union_le _ _
  linarith

theorem sparse_of_finite {S : Set ℕ} (h : S.Finite) : Sparse S := by
  intro ε hε
  obtain ⟨N₀, hN⟩ := exists_nat_ge (S.ncard / ε)
  refine ⟨N₀, fun N hm => ?_⟩
  have h₁ : ((S ∩ Set.Icc 1 N).ncard : ℝ) ≤ S.ncard := by
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left h
  have h₂ : (S.ncard : ℝ) ≤ N₀ * ε := (div_le_iff₀ hε).1 hN
  have h₃ : (N₀ : ℝ) ≤ N := by exact_mod_cast hm
  nlinarith

theorem Sparse.biUnion {α : Type*} {Z : Set α} (hZ : Z.Finite) {S : α → Set ℕ}
    (h : ∀ z ∈ Z, Sparse (S z)) : Sparse (⋃ z ∈ Z, S z) := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => simpa using sparse_of_finite Set.finite_empty
  | insert _ _ ih =>
    rw [Set.biUnion_insert]
    exact (h _ (.inl rfl)).union (ih fun z hz => h z (.inr hz))

/-- A set that meets few residue classes. -/
theorem sparse_of_residues {S : Set ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Q : ℕ) (R : Finset ℕ), 0 < Q ∧ (R.card : ℝ) ≤ ε * Q ∧
      ∀ n ∈ S, n % Q ∈ R) : Sparse S := by
  intro ε hε
  obtain ⟨Q, R, hQ, hR, hS⟩ := h (ε / 2) (by linarith)
  refine ⟨Q, fun N hN => ?_⟩
  have sub : S ∩ Set.Icc 1 N ⊆ ((R ×ˢ Finset.range (N / Q + 1)).image fun x => x.1 + Q * x.2 :
      Finset ℕ) := by
    rintro n ⟨hn, h₁, h₂⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(n % Q, n / Q), ⟨hS n hn, Nat.lt_succ_of_le (Nat.div_le_div_right h₂)⟩,
      Nat.mod_add_div n Q⟩
  have h₁ : (S ∩ Set.Icc 1 N).ncard ≤ R.card * (N / Q + 1) := by
    refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  have h₂ : ((N / Q : ℕ) : ℝ) ≤ N / Q := Nat.cast_div_le
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h₃ : (1 : ℝ) ≤ N / Q := by
    rw [le_div_iff₀ hQ', one_mul]; exact_mod_cast hN
  calc ((S ∩ Set.Icc 1 N).ncard : ℝ) ≤ R.card * ((N / Q : ℕ) + 1) := by exact_mod_cast h₁
    _ ≤ ε / 2 * Q * (N / Q + N / Q) := by gcongr
    _ = ε * N := by field_simp; ring

/-! ### Recurrent sequences -/

/-- The sequence `u` satisfies the linear recurrence given by the polynomial `F`. -/
def Recurrent (F : ℤ[X]) (u : ℕ → ℤ) : Prop := ∀ m, (F.sum fun i c => c * u (m + i)) = 0

/-- Modulo a prime `q` at which the polynomial splits, a shift by `q` is a shift by `1`. -/
theorem Recurrent.shift {F : ℤ[X]} {u : ℕ → ℤ} (h : Recurrent F u) {q : ℕ}
    (hG : F.map (Int.castRingHom (ZMod q)) ∣ X ^ q - X) (m : ℕ) :
    (u (m + q) : ZMod q) = u (m + 1) := by
  -- evaluation of polynomials on the sequence
  let L : ℕ → (ZMod q)[X] →ₗ[ZMod q] ZMod q := fun m =>
    Polynomial.lsum fun i => LinearMap.mulRight (ZMod q) (u (m + i) : ZMod q)
  have hL : ∀ (m : ℕ) (G : (ZMod q)[X]), L m G = G.sum fun i c => c * (u (m + i) : ZMod q) :=
    fun m G => rfl
  have hX : ∀ (m j : ℕ) (G : (ZMod q)[X]), L m (G * X ^ j) = L (m + j) G := by
    intro m j G
    induction G using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq]
    | monomial n a =>
      rw [monomial_mul_X_pow, hL, hL, sum_monomial_index _ _ (by simp),
        sum_monomial_index _ _ (by simp)]
      congr 3; ring
  have hF : ∀ m, L m (F.map (Int.castRingHom (ZMod q))) = 0 := by
    intro m
    have cast : ∀ F : ℤ[X], L m (F.map (Int.castRingHom (ZMod q))) =
        ((F.sum fun i c => c * u (m + i) : ℤ) : ZMod q) := by
      intro F
      induction F using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [Polynomial.map_add, map_add, hp, hq, sum_add_index _ _ _ (by simp) (by simp [add_mul]),
          Int.cast_add]
      | monomial n a =>
        rw [map_monomial, hL, sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp)]
        simp
    rw [cast, h m, Int.cast_zero]
  have pow : ∀ j, L m (X ^ j) = u (m + j) := fun j => by
    rw [← monomial_one_right_eq_X_pow, hL, sum_monomial_index _ _ (by simp), one_mul]
  have key : L m (X ^ q - X ^ 1) = 0 := by
    rw [pow_one]
    obtain ⟨H, e⟩ := hG
    rw [e]
    clear e
    induction H using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, hX, mul_comm, ← smul_eq_C_mul, map_smul, hF,
        smul_zero]
  rwa [map_sub, pow, pow, sub_eq_zero] at key

/-- Modulo a prime at which the polynomial splits the sequence has the period `q - 1`. -/
theorem Recurrent.period {F : ℤ[X]} {u : ℕ → ℤ} (h : Recurrent F u) {q : ℕ} (hq : q.Prime)
    (hF : F.map (Int.castRingHom (ZMod q)) ∣ X ^ q - X) (k m : ℕ) :
    (q : ℤ) ∣ u (m + 1 + k * (q - 1)) - u (m + 1) := by
  have step : ∀ m, (u (m + 1 + (q - 1)) : ZMod q) = u (m + 1) := by
    intro m
    rw [show m + 1 + (q - 1) = m + q by have := hq.one_lt; omega, h.shift hF]
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  symm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, show m + 1 + k * (q - 1) = m + k * (q - 1) + 1 by ring, ← step]
    congr 2
    ring

/-- **The values of the sequence have density zero.** -/
theorem Recurrent.sparse {F : ℤ[X]} {u : ℕ → ℤ} (h : Recurrent F u)
    (hF : (F.map (Int.castRingHom ℚ)).Separable) : Sparse {n | ∃ m, n = (u m).natAbs} := by
  -- moduli with a short period
  have moduli : ∀ t : ℕ, ∃ Q p : ℕ, 0 < Q ∧ 2 ^ t * p ≤ Q ∧ 0 < p ∧
      ∀ m, (Q : ℤ) ∣ u (m + 1 + 2 * p) - u (m + 1) := by
    intro t
    induction t with
    | zero => exact ⟨1, 1, by simp, by simp, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨Q, p, hQ, hp, hp₀, hu⟩ := ih
      obtain ⟨q, hq, hqN, hd⟩ := exists_split_prime hF (N := 2 * Q) (by positivity)
      have h2 : q ≠ 2 := by rintro rfl; exact hqN ⟨Q, by push_cast; ring⟩
      obtain ⟨r, hr⟩ := hq.odd_of_ne_two h2
      have hr₀ : 0 < r := by have := hq.two_le; omega
      refine ⟨Q * q, p * r, by have := hq.pos; positivity, ?_, by positivity, fun m => ?_⟩
      · rw [pow_succ, hr]
        nlinarith [Nat.mul_le_mul hp (show 2 * r ≤ 2 * r + 1 by omega)]
      · have cop : IsCoprime (Q : ℤ) q := by
          rw [Nat.isCoprime_iff_coprime, Nat.coprime_comm, hq.coprime_iff_not_dvd]
          exact fun hd => hqN ((Int.natCast_dvd_natCast.2 hd).mul_left 2)
        push_cast
        refine cop.mul_dvd ?_ ?_
        · have many : ∀ k : ℕ, (Q : ℤ) ∣ u (m + 1 + 2 * p * k) - u (m + 1) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              have := (hu (m + 2 * p * k)).add ih
              rw [show m + 2 * p * k + 1 = m + 1 + 2 * p * k by ring, sub_add_sub_cancel,
                show m + 1 + 2 * p * k + 2 * p = m + 1 + 2 * p * (k + 1) by ring] at this
              exact this
          rw [← mul_assoc]; exact many r
        · have := h.period hq hd p m
          rwa [show p * (q - 1) = 2 * (p * r) by rw [hr, Nat.add_sub_cancel]; ring] at this
  have main : Sparse {n | ∃ m, n = (u (m + 1)).natAbs} := by
    refine sparse_of_residues fun ε hε => ?_
    obtain ⟨t, ht⟩ := exists_nat_gt (4 / ε)
    obtain ⟨Q, p, hQ, hp, hp₀, hu⟩ := moduli t
    refine ⟨Q, (Finset.range (2 * p)).image (fun m => (u (m + 1) % Q).natAbs) ∪
      (Finset.range (2 * p)).image (fun m => (-u (m + 1) % Q).natAbs), hQ, ?_, ?_⟩
    · have h₁ : (((Finset.range (2 * p)).image (fun m => (u (m + 1) % Q).natAbs) ∪
          (Finset.range (2 * p)).image (fun m => (-u (m + 1) % Q).natAbs)).card : ℝ) ≤ 4 * p := by
        have := (Finset.card_union_le _ _).trans (add_le_add
          (Finset.card_image_le (s := Finset.range (2 * p)) (f := fun m => (u (m + 1) % Q).natAbs))
          (Finset.card_image_le (s := Finset.range (2 * p))
            (f := fun m => (-u (m + 1) % Q).natAbs)))
        rw [Finset.card_range] at this
        exact_mod_cast this.trans (by omega : 2 * p + 2 * p ≤ 4 * p)
      have h₂ : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast t.lt_two_pow_self.le
      have h₃ : (2 : ℝ) ^ t * p ≤ Q := by exact_mod_cast hp
      have h₄ : 4 < t * ε := (div_lt_iff₀ hε).1 ht
      have h₅ : (0 : ℝ) < p := by exact_mod_cast hp₀
      calc _ ≤ (4 : ℝ) * p := h₁
        _ ≤ ε * (2 ^ t * p) := by nlinarith [mul_le_mul_of_nonneg_right h₂ (mul_pos hε h₅).le]
        _ ≤ ε * Q := by gcongr
    · rintro _ ⟨m, rfl⟩
      -- reduce the index modulo the period
      have red : ∀ m, ∃ m' < 2 * p, (Q : ℤ) ∣ u (m + 1) - u (m' + 1) := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          by_cases hm : m < 2 * p
          · exact ⟨m, hm, by simp⟩
          · obtain ⟨m', hm', hd⟩ := ih (m - 2 * p) (by omega)
            refine ⟨m', hm', ?_⟩
            have := (hu (m - 2 * p)).add hd
            rwa [sub_add_sub_cancel, show m - 2 * p + 1 + 2 * p = m + 1 by omega] at this
      obtain ⟨m', hm', hd⟩ := red m
      have e : ∀ x y : ℤ, (Q : ℤ) ∣ x - y → 0 ≤ x → x.natAbs % Q = (y % Q).natAbs := by
        intro x y hd hx
        rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hd)]
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
        rw [← Int.natCast_emod, Int.natAbs_natCast, Int.natAbs_natCast]
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases le_total 0 (u (m + 1)) with h0 | h0
      · exact .inl ⟨m', Finset.mem_range.2 hm', (e _ _ hd h0).symm⟩
      · refine .inr ⟨m', Finset.mem_range.2 hm', ?_⟩
        rw [← e (-u (m + 1)) (-u (m' + 1)) (by rw [neg_sub_neg, ← neg_sub]; exact hd.neg_right)
          (by omega), Int.natAbs_neg]
  refine (main.union (sparse_of_finite (Set.finite_singleton (u 0).natAbs))).mono ?_
  rintro _ ⟨m | m, rfl⟩
  · exact .inr rfl
  · exact .inl ⟨m, rfl⟩

/-! ### The polynomial of a cylinder -/

/-- The power of two in an integer is unique. -/
theorem two_pow_unique {x y : ℕ} {m n : ℤ} (hm : Odd m) (hn : Odd n)
    (h : 2 ^ x * m = 2 ^ y * n) : x = y := by
  wlog hxy : x ≤ y generalizing x y m n
  · exact (this hn hm h.symm (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [pow_add, mul_assoc] at h
  have h' := mul_left_cancel₀ (by positivity) h
  rcases d with _ | d
  · rfl
  · rw [h', pow_succ, mul_right_comm] at hm
    exact absurd hm (Int.not_odd_iff_even.2 (even_two.mul_left _))

/-- The equation at a double root is impossible: compare the powers of `2` on both sides. -/
theorem no_double_root {N a b : ℕ} (hN : N ≠ 0) (hab : a ≠ b) (h : N + a ≠ b)
    (e : N ^ N * ((b : ℤ) - a).natAbs ^ a * ((N : ℤ) + a - b).natAbs ^ b =
      ((b : ℤ) - a).natAbs ^ b * ((N : ℤ) + a - b).natAbs ^ (N + a)) : False := by
  have hs : ((N : ℤ)) = (b - a) + (N + a - b) := by ring
  obtain ⟨x, n, hn, en⟩ := Nat.exists_eq_two_pow_mul_odd hN
  obtain ⟨y, l, hl, el⟩ := Nat.exists_eq_two_pow_mul_odd
    (show ((b : ℤ) - a).natAbs ≠ 0 by omega)
  obtain ⟨z, k, hk, ek⟩ := Nat.exists_eq_two_pow_mul_odd
    (show ((N : ℤ) + a - b).natAbs ≠ 0 by omega)
  -- the exponents of `2`
  have v : x * N + y * a + z * b = y * b + z * (N + a) := by
    refine two_pow_unique (m := n ^ N * l ^ a * k ^ b) (n := l ^ b * k ^ (N + a)) ?_ ?_ ?_
    · exact_mod_cast (hn.pow.mul hl.pow).mul hk.pow
    · exact_mod_cast hl.pow.mul hk.pow
    · have e' : (2 ^ x * n) ^ N * (2 ^ y * l) ^ a * (2 ^ z * k) ^ b =
          (2 ^ y * l) ^ b * (2 ^ z * k) ^ (N + a) := by
        rw [← en, ← el, ← ek]; exact e
      have e'' : ((2 : ℤ) ^ x * n) ^ N * (2 ^ y * l) ^ a * (2 ^ z * k) ^ b =
          (2 ^ y * l) ^ b * (2 ^ z * k) ^ (N + a) := by exact_mod_cast e'
      simp only [mul_pow, ← pow_mul] at e''
      simp only [pow_add _ (_ + _), pow_add _ (y * b), pow_add _ (x * N)] at e'' ⊢
      linear_combination e''
  have hn' : Odd (n : ℤ) := by exact_mod_cast hn
  -- odd parts with sign
  obtain ⟨l', hl', el'⟩ : ∃ l' : ℤ, Odd l' ∧ (b : ℤ) - a = 2 ^ y * l' := by
    have hl : Odd (l : ℤ) := by exact_mod_cast hl
    have el : ((((b : ℤ) - a).natAbs : ℕ) : ℤ) = 2 ^ y * l := by exact_mod_cast el
    rcases Int.natAbs_eq ((b : ℤ) - a) with h | h
    · exact ⟨l, hl, by rw [h, el]⟩
    · exact ⟨-l, hl.neg, by rw [h, el]; ring⟩
  obtain ⟨k', hk', ek'⟩ : ∃ k' : ℤ, Odd k' ∧ (N : ℤ) + a - b = 2 ^ z * k' := by
    have hk : Odd (k : ℤ) := by exact_mod_cast hk
    have ek : ((((N : ℤ) + a - b).natAbs : ℕ) : ℤ) = 2 ^ z * k := by exact_mod_cast ek
    rcases Int.natAbs_eq ((N : ℤ) + a - b) with h | h
    · exact ⟨k, hk, by rw [h, ek]⟩
    · exact ⟨-k, hk.neg, by rw [h, ek]; ring⟩
  have en' : (N : ℤ) = 2 ^ x * n := by exact_mod_cast en
  have v' : (x : ℤ) * N = y * (b - a) + z * (N + a - b) := by
    have : (x : ℤ) * N + y * a + z * b = y * b + z * (N + a) := by exact_mod_cast v
    linear_combination this
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  rcases lt_trichotomy y z with hyz | rfl | hyz
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hyz
    have hxy : x = y := two_pow_unique hn' (n := l' + 2 * (2 ^ d * k'))
      (hl'.add_even (even_two_mul _)) (by rw [← en', hs, el', ek']; ring)
    subst hxy
    have : ((d : ℤ) + 1) * (N + a - b) = 0 := by push_cast at v'; linear_combination -v'
    rcases mul_eq_zero.1 this with h | h <;> omega
  · have hxy : (x : ℤ) = y := mul_right_cancel₀ hN' (by linear_combination v')
    have hxy : x = y := by exact_mod_cast hxy
    subst hxy
    have : (n : ℤ) = l' + k' := mul_left_cancel₀ (pow_ne_zero x two_ne_zero)
      (by rw [← en', mul_add, ← el', ← ek']; exact hs)
    rw [this] at hn'
    exact absurd hn' (Int.not_odd_iff_even.2 (hl'.add_odd hk'))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hyz
    have hxz : x = z := two_pow_unique hn' (n := k' + 2 * (2 ^ d * l'))
      (hk'.add_even (even_two_mul _)) (by rw [← en', hs, el', ek']; ring)
    subst hxz
    have : ((d : ℤ) + 1) * (b - a) = 0 := by push_cast at v'; linear_combination -v'
    rcases mul_eq_zero.1 this with h | h <;> omega

/-- The polynomial `± (1 + X) ^ N X ^ a - X ^ b` is squarefree. -/
theorem separable_cyl {N a b : ℕ} (hN : N ≠ 0) (hab : a = 0 ∨ b = 0) :
    (((-1) ^ N * (1 + X) ^ N * X ^ a - X ^ b : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
  have hp : ((-1) ^ N * (1 + X) ^ N * X ^ a - X ^ b : ℤ[X]).map (Int.castRingHom ℚ) =
      (-1) ^ N * (1 + X) ^ N * X ^ a - X ^ b := by simp
  rw [hp, Polynomial.Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h₁ : (-1) ^ N * (1 + z) ^ N * z ^ a = z ^ b := by simpa [sub_eq_zero] using h₁
  have h₂ : (-1) ^ N * ((N * (1 + z) ^ (N - 1)) * z ^ a + (1 + z) ^ N * (a * z ^ (a - 1))) =
      b * z ^ (b - 1) := by
    have e : derivative ((-1) ^ N * (1 + X) ^ N * X ^ a - X ^ b : ℚ[X]) =
        C ((-1) ^ N) * ((C (N : ℚ) * (1 + X) ^ (N - 1)) * X ^ a +
          (1 + X) ^ N * (C (a : ℚ) * X ^ (a - 1))) - C (b : ℚ) * X ^ (b - 1) := by
      have : ((-1) ^ N : ℚ[X]) = C ((-1) ^ N) := by simp
      rw [this, mul_assoc, derivative_sub, derivative_C_mul, derivative_mul, derivative_pow,
        derivative_X_pow, derivative_X_pow, derivative_add, derivative_X, derivative_one]
      ring
    rw [e] at h₂
    simpa [sub_eq_zero] using h₂
  have hz : z ≠ 0 := by
    rintro rfl
    rcases hab with rfl | rfl
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [hN] at h₂
      · simp [hb.ne'] at h₁
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [hN] at h₂
      · simp [ha.ne'] at h₁
  have hz' : 1 + z ≠ 0 := by
    intro h
    rw [h, zero_pow hN, mul_zero, zero_mul] at h₁
    exact pow_ne_zero b hz h₁.symm
  -- the logarithmic derivative shows that `z` is rational
  have pred : ∀ (w : ℂ) (m : ℕ), w * (m * w ^ (m - 1)) = m * w ^ m := by
    rintro w (_ | m)
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have rat : ((N : ℂ) + a - b) * z = b - a := by
    have : z ^ b * (((N : ℂ) + a - b) * z - (b - a)) = 0 := by
      have e₁ := pred (1 + z) N
      have e₂ := pred z a
      have e₃ := pred z b
      linear_combination (z * (1 + z)) * h₂ - (-1) ^ N * z ^ a * z * e₁ -
        (-1) ^ N * (1 + z) ^ N * (1 + z) * e₂ + (1 + z) * e₃ - (N * z + a * (1 + z)) * h₁
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero b hz))
  have hba : a ≠ b := by
    rintro rfl
    simp [hN', hz] at rat
  have hNa : N + a ≠ b := by
    intro h
    rw [← h] at rat
    push_cast at rat
    refine hN' ?_
    linear_combination -rat
  refine no_double_root hN hba hNa ?_
  have n₁ : ‖(b : ℂ) - a‖ = (((b : ℤ) - a).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast]; push_cast; rfl
  have n₂ : ‖(N : ℂ) + a - b‖ = (((N : ℤ) + a - b).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast]; push_cast; rfl
  have r₁ : (((N : ℤ) + a - b).natAbs : ℝ) * ‖z‖ = ((b : ℤ) - a).natAbs := by
    rw [← n₁, ← n₂, ← norm_mul, rat]
  have r₂ : (((N : ℤ) + a - b).natAbs : ℝ) * ‖1 + z‖ = N := by
    rw [← n₂, ← norm_mul, ← Complex.norm_natCast]
    congr 1
    linear_combination rat
  have r₃ : ‖1 + z‖ ^ N * ‖z‖ ^ a = ‖z‖ ^ b := by
    have := congrArg norm h₁
    simpa using this
  set l := ((b : ℤ) - a).natAbs
  set k := ((N : ℤ) + a - b).natAbs
  have : (N : ℝ) ^ N * l ^ a * k ^ b = l ^ b * k ^ (N + a) := by
    rw [← r₁]
    nth_rewrite 1 [← r₂]
    rw [mul_pow, mul_pow, mul_pow, ← r₃, pow_add]
    ring
  exact_mod_cast this

end Repeats
