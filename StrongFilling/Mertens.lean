module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-!
# Primes between `N^0.25` and `N^0.33`

`abs_primeSum_sub_log`: the sum of `log p / p` over the primes up to `x` is `log x + O(1)`
(Mertens' first theorem), from the prime factorization of `n!`. Cut into eight ranges, it gives
`sum_primes`: the sum of `1 / p` over the primes in `(N^0.25, N^0.33]` is at least `0.2725` for
large `N`.
-/

@[expose] public section

namespace StrongFilling

open Finset Real Filter
open scoped Nat

/-- The sum of `log p / p` over the primes up to `x`. -/
noncomputable def primeSum (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p / p

lemma log_factorial_eq (n : ℕ) :
    log (n ! : ℕ) = ∑ p ∈ Ioc 0 n with p.Prime, ((n !).factorization p : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ (fun p hp => ?_) _ fun p _ => by simp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  simp only [mem_filter, mem_Ioc]
  exact ⟨⟨hp.1.pos, (Nat.Prime.dvd_factorial hp.1).mp hp.2.1⟩, hp.1⟩

lemma primeSum_le {n : ℕ} (hn : 1 ≤ n) : primeSum n ≤ log n + log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : log (n ! : ℕ) ≤ n * log n := by
    rw [← log_pow]
    exact log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast n.factorial_le_pow)
  have h2 : n * primeSum n ≤ log (n ! : ℕ) + Chebyshev.theta n := by
    rw [log_factorial_eq, primeSum, Chebyshev.theta, Nat.floor_natCast, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    simp only [mem_filter, mem_Ioc] at hp
    obtain ⟨⟨-, hpn⟩, hp⟩ := hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have h3 : n / p ≤ (n !).factorization p := by
      rw [Nat.factorization_factorial hp (Nat.lt_succ_self _)]
      have := single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
        (mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos hp.one_lt hpn)⟩)
      simpa using this
    have h4 : n < p * (n / p + 1) := Nat.lt_mul_div_succ n hp.pos
    have h5 : (n : ℝ) ≤ p * ((n !).factorization p + 1) := by
      exact_mod_cast h4.le.trans (Nat.mul_le_mul_left p (Nat.add_le_add_right h3 1))
    have h6 : (n : ℝ) / p ≤ (n !).factorization p + 1 := by
      rw [div_le_iff₀ hp0]
      linarith
    calc (n : ℝ) * (log p / p) = n / p * log p := by ring
      _ ≤ ((n !).factorization p + 1) * log p :=
        mul_le_mul_of_nonneg_right h6 (log_natCast_nonneg p)
      _ = _ := by ring
  have h3 := Chebyshev.theta_le_log4_mul_x hn0.le
  refine le_of_mul_le_mul_left ?_ hn0
  linarith

lemma log_div_sub_one {p : ℕ} (hp : 2 ≤ p) :
    log p / ((p : ℝ) - 1) ≤ log p / p + 4 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hs : 0 < √(p : ℝ) := sqrt_pos.mpr hp0
  have h1 : log p ≤ 2 * √(p : ℝ) := by
    have := log_le_sub_one_of_pos hs
    rw [log_sqrt hp0.le] at this
    linarith
  have h2 : (p : ℝ) ^ ((3 : ℝ) / 2) = p * √p := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add hp0, rpow_one, ← sqrt_eq_rpow]
  have h3 : √(p : ℝ) * √p = p := mul_self_sqrt hp0.le
  have h4 : 0 < (p : ℝ) - 1 := by linarith
  have h5 : log p / ((p : ℝ) - 1) = log p / p + log p / (p * (p - 1)) := by
    field_simp
    ring
  rw [h2, h5, ← div_eq_mul_inv]
  refine add_le_add_right ?_ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc log p * (p * √p) ≤ 2 * √p * (p * √p) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * p * p := by linear_combination (2 * (p : ℝ)) * h3
    _ ≤ _ := by nlinarith

lemma le_primeSum : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → log n - B ≤ primeSum n := by
  have hB : Summable fun p : ℕ => 4 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  have h0 (p : ℕ) : 0 ≤ 4 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by positivity
  refine ⟨1 + ∑' p : ℕ, 4 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹, add_nonneg zero_le_one (tsum_nonneg h0),
    fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast n.factorial_pos
  have h1 : n * log n - n ≤ log (n ! : ℕ) := by
    have h := log_le_log (by positivity) (Real.pow_div_factorial_le_exp n hn0.le n)
    rw [log_exp, log_div (by positivity) hf.ne', log_pow] at h
    linarith
  have h2 : log (n ! : ℕ) ≤
      n * (primeSum n + ∑' p : ℕ, 4 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
      (hB.sum_le_tsum ({p ∈ Ioc 0 n | p.Prime}) fun p _ => h0 p) _) hn0.le)
    rw [log_factorial_eq, primeSum, Nat.floor_natCast, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp := (mem_filter.mp hp).2
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      linarith
    have h3 : (p - 1) * (n !).factorization p ≤ n := by
      rw [Nat.sub_one_mul_factorization_factorial hp]
      exact Nat.sub_le _ _
    have h3 : ((p : ℝ) - 1) * (n !).factorization p ≤ n := by
      rw [← Nat.cast_one, ← Nat.cast_sub hp.one_le]
      exact_mod_cast h3
    calc ((n !).factorization p : ℝ) * log p ≤ n / (p - 1) * log p := by
          refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg p)
          rw [le_div_iff₀ hp1]
          linarith
      _ = n * (log p / (p - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_div_sub_one hp.two_le) hn0.le
  refine le_of_mul_le_mul_left ?_ hn0
  linarith

/-- **Mertens' first theorem.** -/
theorem abs_primeSum_sub_log : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → |primeSum x - log x| ≤ K := by
  obtain ⟨B, hB, h⟩ := le_primeSum
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨B + log 2 + log 4, by linarith, fun x hx => ?_⟩
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hn' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have e : primeSum x = primeSum ⌊x⌋₊ := by rw [primeSum, primeSum, Nat.floor_natCast]
  have h5 : log ⌊x⌋₊ ≤ log x := log_le_log (by linarith) (Nat.floor_le (by linarith))
  have h6 : log x ≤ log 2 + log ⌊x⌋₊ := by
    rw [← log_mul (by norm_num) (by linarith)]
    exact log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one x])
  rw [e, abs_le]
  constructor <;> linarith [h _ hn, primeSum_le hn]

/-- The sum of `1 / p` over the primes in `(x, y]`. -/
lemma sum_range_primes : ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y → 1 < y →
    (log y - log x - K) / log y ≤ ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, 1 / (p : ℝ) := by
  obtain ⟨K, hK, h⟩ := abs_primeSum_sub_log
  refine ⟨2 * K, by linarith, fun x y hx hxy hy => ?_⟩
  have hly := log_pos hy
  have h1 := (abs_le.mp (h x hx)).2
  have h2 := (abs_le.mp (h y (hx.trans hxy))).1
  have h3 : primeSum y = primeSum x + ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, log p / p := by
    simp only [primeSum, sum_filter]
    exact (sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hxy)).symm
  have h4 : ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, log p / p ≤
      log y * ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, 1 / (p : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    simp only [mem_filter, mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (log_le_log hp0 ((Nat.le_floor_iff (by linarith)).mp hp.1.2)) hp0.le
  rw [div_le_iff₀ hly]
  linarith

/-- The primes in `(N^0.25, N^0.33]`. -/
noncomputable def primes (N : ℕ) : Finset ℕ :=
  {p ∈ Ioc ⌊(N : ℝ) ^ ((25 : ℝ) / 100)⌋₊ ⌊(N : ℝ) ^ ((33 : ℝ) / 100)⌋₊ | p.Prime}

lemma mem_primes {N p : ℕ} (h : p ∈ primes N) :
    p.Prime ∧ (N : ℝ) ^ ((25 : ℝ) / 100) < p ∧ (p : ℝ) ≤ (N : ℝ) ^ ((33 : ℝ) / 100) := by
  simp only [primes, mem_filter, mem_Ioc] at h
  exact ⟨h.2, Nat.lt_of_floor_lt h.1.1, (Nat.le_floor_iff (by positivity)).mp h.1.2⟩

theorem sum_primes : ∀ᶠ N : ℕ in atTop, 2725 / 10000 ≤ ∑ p ∈ primes N, 1 / (p : ℝ) := by
  obtain ⟨K, hK, h⟩ := sum_range_primes
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (100000 * K), eventually_ge_atTop 2] with N hL hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hL0 : 0 < log (N : ℝ) := log_pos hN1
  let g (j : ℕ) : ℕ := ⌊(N : ℝ) ^ ((j : ℝ) / 100)⌋₊
  have gm : Monotone g := fun i j hij => Nat.floor_mono
    (rpow_le_rpow_of_exponent_le hN1.le (by gcongr))
  have step (j : ℕ) : 999 / 1000 * (1 / ((j : ℝ) + 1)) ≤
      ∑ p ∈ Ioc (g j) (g (j + 1)) with p.Prime, 1 / (p : ℝ) := by
    refine le_trans ?_ (h ((N : ℝ) ^ ((j : ℝ) / 100)) ((N : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 100))
      (one_le_rpow hN1.le (by positivity))
      (rpow_le_rpow_of_exponent_le hN1.le (by push_cast; gcongr; linarith))
      (one_lt_rpow hN1 (by positivity)))
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [log_rpow (by linarith), log_rpow (by linarith), le_div_iff₀ (by positivity)]
    have e : 999 / 1000 * (1 / ((j : ℝ) + 1)) * (((j + 1 : ℕ) : ℝ) / 100 * log N) =
        999 / 100000 * log N := by
      push_cast
      field_simp
      norm_num
    rw [e]
    push_cast
    linarith
  have total (k : ℕ) : ∑ j ∈ range k, 999 / 1000 * (1 / (((25 + j : ℕ) : ℝ) + 1)) ≤
      ∑ p ∈ Ioc (g 25) (g (25 + k)) with p.Prime, 1 / (p : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := sum_Ioc_consecutive (fun p : ℕ => if p.Prime then 1 / (p : ℝ) else 0)
        (gm (show 25 ≤ 25 + k by omega)) (gm (show 25 + k ≤ 25 + k + 1 by omega))
      simp only [← sum_filter] at e
      rw [sum_range_succ, ← add_assoc 25 k 1, ← e]
      exact add_le_add ih (step (25 + k))
  have h8 := total 8
  have e : primes N = {p ∈ Ioc (g 25) (g (25 + 8)) | p.Prime} := by
    simp only [primes, g]
    norm_num
  rw [e]
  refine le_trans ?_ h8
  norm_num [sum_range_succ]

end StrongFilling
