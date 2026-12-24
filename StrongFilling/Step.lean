module

public import StrongFilling.Mertens
public import StrongFilling.Cells
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# One step of the recursion (Lemma 3)

`Fill A A' c N`: every rectangle with shorter side `N` and longer side at most `(3 + 1 / log N) N`
can be tiled by at most `A' (log N)^8` different squares that avoid any `N / (A (log N)^13)` given
sides. `fill_step` derives it for `N` from smaller values: the rectangle is cut into nine cells,
each cell is divisible by a prime that divides few forbidden sides, and the cell divided by this
prime is filled by the statement for smaller `N`.
-/

@[expose] public section

namespace StrongFilling

open Finset Real Filter SquareTilings

def Fill (A A' c : ℝ) (N : ℕ) : Prop :=
  ∀ U V : ℕ, N ≤ U → N ≤ V → (U = N ∨ V = N) → (U : ℝ) ≤ (3 + 1 / log N) * N →
    (V : ℝ) ≤ (3 + 1 / log N) * N → ∀ X : Finset ℕ, #X * (A * log N ^ 13) ≤ N →
    ∃ S, TilesRect U V S ∧ (∀ x ∈ S, x ∉ X ∧ c * N ≤ x * log N ^ 4 ∧ 8 * x ≤ N) ∧
      (#S : ℝ) ≤ A' * log N ^ 8

lemma eventually_log_pow (C : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C * log N ^ k ≤ (N : ℝ) ^ ε := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (c := 1 / (|C| + 1)) (by positivity)
  filter_upwards [h] with N h
  have h0 : 0 ≤ log (N : ℝ) ^ k := pow_nonneg (log_natCast_nonneg N) k
  have h1 : 0 ≤ (N : ℝ) ^ ε := by positivity
  simp only [Function.comp_apply, rpow_natCast, Real.norm_eq_abs] at h
  rw [abs_of_nonneg h0, abs_of_nonneg h1, one_div, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) h0]

/-- What is needed of a large number `N`. -/
structure Large (N : ℕ) : Prop where
  two_le_log : 2 ≤ log (N : ℝ)
  prod : 1000 * log (N : ℝ) * (N : ℝ) ^ ((99 : ℝ) / 100) ≤ N
  count : 5120 * log (N : ℝ) ^ 21 ≤ (N : ℝ) ^ ((63 : ℝ) / 100)
  root : 4 ≤ (N : ℝ) ^ ((17 : ℝ) / 100)
  primes : 2725 / 10000 ≤ ∑ p ∈ primes N, 1 / (p : ℝ)
  small : 800 ≤ (N : ℝ) ^ ((25 : ℝ) / 100)

lemma eventually_large : ∀ᶠ N : ℕ in atTop, Large N := by
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr {ε : ℝ} (hε : 0 < ε) : Tendsto (fun N : ℕ => (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 2,
    eventually_log_pow 1000 1 (show (0 : ℝ) < 1 / 100 by norm_num),
    eventually_log_pow 5120 21 (show (0 : ℝ) < 63 / 100 by norm_num),
    (hr (show (0 : ℝ) < 17 / 100 by norm_num)).eventually_ge_atTop 4, sum_primes,
    (hr (show (0 : ℝ) < 25 / 100 by norm_num)).eventually_ge_atTop 800, eventually_ge_atTop 1]
    with N h1 h2 h3 h4 h5 h6 h7
  refine ⟨h1, ?_, h3, h4, h5, h6⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast h7
  rw [pow_one] at h2
  calc _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((99 : ℝ) / 100) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = N := by rw [← rpow_add hN]; norm_num

/-- At most three primes above `N ^ 0.25` divide a positive integer up to `N`. -/
lemma card_dvd_le {N x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ N) : #{p ∈ primes N | p ∣ x} ≤ 3 := by
  by_contra! h
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  have hT' (p : ℕ) (hp : p ∈ T) := mem_filter.mp (hT hp)
  have h3 : ∏ p ∈ T, p ∣ x := prod_primes_dvd x (fun p hp => (mem_primes (hT' p hp).1).1.prime)
    fun p hp => (hT' p hp).2
  have h4 : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_dvd h1 h3).trans h2
  have hN : (0 : ℝ) < N := by exact_mod_cast h1.trans h2
  have h5 : ∏ _p ∈ T, (N : ℝ) ^ ((25 : ℝ) / 100) < ∏ p ∈ T, (p : ℝ) :=
    prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity)
      (fun p hp => (mem_primes (hT' p hp).1).2.1) (card_pos.mp (by omega))
  rw [prod_const, hc, ← rpow_natCast, ← rpow_mul hN.le] at h5
  norm_num at h5
  push_cast at h4
  linarith

/-- Apart from at most two given primes, some prime divides few elements of `X`. -/
lemma exists_prime {N : ℕ} (hN : Large N) {X : Finset ℕ} (hX : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N)
    {T : Finset ℕ} (hT : #T ≤ 2) :
    ∃ p ∈ primes N, p ∉ T ∧ p * #{x ∈ X | p ∣ x} ≤ (112 / 10 : ℝ) * #X := by
  by_contra! h
  have h1 : 27 / 100 ≤ ∑ p ∈ primes N \ T, 1 / (p : ℝ) := by
    have h2 : ∑ p ∈ primes N ∩ T, 1 / (p : ℝ) ≤ ∑ _p ∈ primes N ∩ T, (1 : ℝ) / 800 :=
      sum_le_sum fun p hp => one_div_le_one_div_of_le (by norm_num)
        (hN.small.trans (mem_primes (mem_inter.mp hp).1).2.1.le)
    have h3 : (#(primes N ∩ T) : ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card inter_subset_right).trans hT
    rw [sum_const, nsmul_eq_mul] at h2
    have h4 := sum_inter_add_sum_sdiff (primes N) T fun p => 1 / (p : ℝ)
    linarith [hN.primes]
  have hne : (primes N \ T).Nonempty := by
    by_contra h2
    rw [not_nonempty_iff_eq_empty.mp h2, sum_empty] at h1
    norm_num at h1
  have h2 : ∑ p ∈ primes N \ T, (112 / 10 : ℝ) * #X * (1 / (p : ℝ)) <
      ∑ p ∈ primes N \ T, (#{x ∈ X | p ∣ x} : ℝ) := by
    refine sum_lt_sum_of_nonempty hne fun p hp => ?_
    obtain ⟨hp, hpT⟩ := mem_sdiff.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primes hp).1.pos
    rw [mul_one_div, div_lt_iff₀ hp0, mul_comm _ (p : ℝ)]
    exact h p hp hpT
  have h3 : ∑ p ∈ primes N \ T, #{x ∈ X | p ∣ x} ≤ #X * 3 := by
    calc _ ≤ ∑ p ∈ primes N, #{x ∈ X | p ∣ x} :=
          sum_le_sum_of_subset (sdiff_subset)
      _ = ∑ x ∈ X, #{p ∈ primes N | p ∣ x} :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p x => p ∣ x)
      _ ≤ _ := sum_le_card_nsmul _ _ _ fun x hx => card_dvd_le (hX x hx).1 (hX x hx).2
  have h3 : ∑ p ∈ primes N \ T, (#{x ∈ X | p ∣ x} : ℝ) ≤ #X * 3 := by exact_mod_cast h3
  rw [← mul_sum] at h2
  have h4 : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  nlinarith

/-- Three different such primes. -/
lemma three_primes {N : ℕ} (hN : Large N) {X : Finset ℕ} (hX : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N) :
    ∃ p : Fin 3 → ℕ, Function.Injective p ∧ ∀ i, p i ∈ primes N ∧
      p i * #{x ∈ X | p i ∣ x} ≤ (112 / 10 : ℝ) * #X := by
  obtain ⟨p, hp, -, hp'⟩ := exists_prime hN hX (T := ∅) (by simp)
  obtain ⟨q, hq, hqT, hq'⟩ := exists_prime hN hX (T := {p}) (by simp)
  obtain ⟨r, hr, hrT, hr'⟩ := exists_prime hN hX (T := {p, q}) card_le_two
  simp only [mem_singleton, mem_insert, not_or] at hqT hrT
  refine ⟨![p, q, r], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    exacts [⟨hp, hp'⟩, ⟨hq, hq'⟩, ⟨hr, hr'⟩]

/-- The size of a part `u` of a side `U`: `M` is the product of the three primes. -/
lemma part_bounds {n L M U u : ℝ} (hn : 0 < n) (hL : 2 ≤ L) (hM : 1 ≤ M)
    (hMn : 1000 * L * M ≤ n) (hU1 : n ≤ U) (hU2 : U ≤ (3 + 1 / L) * n)
    (h1 : U / 3 - 1 ≤ u + 2 * M) (h2 : u ≤ U / 3 + M + 2) :
    n / 3 - 3 * M ≤ u ∧ u ≤ n + n / L / 3 + 3 * M ∧ M ≤ n / L / 1000 ∧ n / L ≤ n / 2 := by
  have hL0 : 0 < L := by linarith
  have e : (3 + 1 / L) * n = 3 * n + n / L := by ring
  have h3 : n / L ≤ n / 2 := div_le_div_of_nonneg_left hn.le (by norm_num) hL
  have h4 : M ≤ n / L / 1000 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith
  rw [e] at hU2
  exact ⟨by linarith, by linarith, h4, h3⟩

/-- One cell `p a × p b`. -/
lemma fill_cell {A A' c : ℝ} (hA : 0 < A) (hA' : 0 < A') {N p a b : ℕ} (hN : Large N)
    (hAA : A * A' ≤ 32 * (N : ℝ) ^ ((4 : ℝ) / 100))
    (hc : 0 < c) (ih : ∀ N' < N, (N : ℝ) ^ ((1 : ℝ) / 2) ≤ N' → Fill A A' c N')
    (hp : p ∈ primes N) {M : ℝ} (hM : M ≤ N / log N / 1000)
    (ha : N / 3 - 3 * M ≤ ((p * a : ℕ) : ℝ) ∧ ((p * a : ℕ) : ℝ) ≤ N + N / log N / 3 + 3 * M)
    (hb : N / 3 - 3 * M ≤ ((p * b : ℕ) : ℝ) ∧ ((p * b : ℕ) : ℝ) ≤ N + N / log N / 3 + 3 * M)
    (hab : p * a ≤ N ∨ p * b ≤ N) {X Y : Finset ℕ} (hX : #X * (A * log N ^ 13) ≤ N)
    (hpX : p * #{x ∈ X | p ∣ x} ≤ (112 / 10 : ℝ) * #X)
    (hY : (#Y : ℝ) ≤ 9 * (A' * (3 / 4 * log N) ^ 8)) :
    ∃ S, TilesRect (p * a) (p * b) S ∧ (∀ x ∈ S, x ∉ X ∧ x ∉ Y ∧ c * N ≤ x * log N ^ 4 ∧
      8 * x ≤ N) ∧ (#S : ℝ) ≤ A' * (3 / 4 * log N) ^ 8 := by
  classical
  obtain ⟨hpp, hp1, hp2⟩ := mem_primes hp
  have hL := hN.two_le_log
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hn : (0 : ℝ) < N := by
    rcases N.eq_zero_or_pos with rfl | h
    · norm_num at hL
    · exact_mod_cast h
  set L := log (N : ℝ) with hLdef
  set n := (N : ℝ) with hndef
  have hL0 : 0 < L := by linarith
  have he : n / L ≤ n / 2 := div_le_div_of_nonneg_left hn.le (by norm_num) hL
  have he0 : 0 < n / L := by positivity
  -- The shorter side after division.
  have hN'a : ((min a b : ℕ) : ℝ) ≤ a := by exact_mod_cast min_le_left a b
  have hN'b : ((min a b : ℕ) : ℝ) ≤ b := by exact_mod_cast min_le_right a b
  have hlow : n / (31 / 10) ≤ p * ((min a b : ℕ) : ℝ) := by
    have h1 : n / (31 / 10) ≤ n / 3 - 3 * M := by linarith
    push_cast at ha hb
    rcases min_choice a b with h | h <;> rw [h] <;> linarith [ha.1, hb.1]
  have hhigh : p * min a b ≤ N := by
    rcases hab with h | h
    · exact (Nat.mul_le_mul_left p (min_le_left a b)).trans h
    · exact (Nat.mul_le_mul_left p (min_le_right a b)).trans h
  have hhigh' : p * ((min a b : ℕ) : ℝ) ≤ n := by
    rw [hndef]
    exact_mod_cast hhigh
  have hor : a = min a b ∨ b = min a b := by omega
  have hmina := min_le_left a b
  have hminb := min_le_right a b
  generalize min a b = N' at *
  have hN'0 : (0 : ℝ) < N' := by
    have : 0 < p * (N' : ℝ) := lt_of_lt_of_le (by positivity) hlow
    exact pos_of_mul_pos_right this hp0.le
  have hroot : n ^ ((1 : ℝ) / 2) ≤ N' := by
    have h1 : n = n ^ ((1 : ℝ) / 2) * n ^ ((17 : ℝ) / 100) * n ^ ((33 : ℝ) / 100) := by
      rw [← rpow_add hn, ← rpow_add hn]
      norm_num
    have h2 : 0 < n ^ ((1 : ℝ) / 2) := by positivity
    refine le_of_mul_le_mul_left (?_ : p * n ^ ((1 : ℝ) / 2) ≤ p * N') hp0
    refine le_trans ?_ hlow
    rw [le_div_iff₀ (by norm_num)]
    calc p * n ^ ((1 : ℝ) / 2) * (31 / 10) ≤
          n ^ ((33 : ℝ) / 100) * n ^ ((1 : ℝ) / 2) * n ^ ((17 : ℝ) / 100) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hp2 h2.le) ?_ (by norm_num)
            (by positivity)
          linarith [hN.root]
      _ = n := by rw [mul_comm (n ^ ((33 : ℝ) / 100)), mul_right_comm, ← h1]
  have hlt : N' < N := by
    have h1 : 2 * N' ≤ p * N' := Nat.mul_le_mul_right _ hpp.two_le
    have h2 : 0 < N' := by exact_mod_cast hN'0
    omega
  have hl1 : log (N' : ℝ) ≤ 3 / 4 * L := by
    have h1 : (N' : ℝ) ≤ n ^ ((3 : ℝ) / 4) := by
      have h2 : n = n ^ ((25 : ℝ) / 100) * n ^ ((3 : ℝ) / 4) := by
        rw [← rpow_add hn]
        norm_num
      have h3 : 0 < n ^ ((25 : ℝ) / 100) := by positivity
      refine le_of_mul_le_mul_left ?_ h3
      rw [← h2]
      exact (mul_le_mul_of_nonneg_right hp1.le hN'0.le).trans hhigh'
    have h2 := log_le_log hN'0 h1
    rwa [log_rpow hn] at h2
  have hl0 : 0 < log (N' : ℝ) := by
    have h2 := log_le_log (by positivity) hroot
    rw [log_rpow hn] at h2
    linarith
  -- The forbidden sides after division.
  have hcount : #(({x ∈ X ∪ Y | p ∣ x}).image (· / p)) * (A * log (N' : ℝ) ^ 13) ≤ N' := by
    have h1 : (#(({x ∈ X ∪ Y | p ∣ x}).image (· / p)) : ℝ) ≤ #{x ∈ X | p ∣ x} + #Y := by
      rw [filter_union]
      exact_mod_cast card_image_le.trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_filter_le _ _) _))
    have h2 : A * log (N' : ℝ) ^ 13 ≤ A * (3 / 4 * L) ^ 13 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hl1 13) hA.le
    have h3 : (p * #{x ∈ X | p ∣ x} : ℝ) * (A * (3 / 4 * L) ^ 13) ≤ 267 / 1000 * n := by
      calc _ ≤ (112 / 10 : ℝ) * #X * (A * (3 / 4 * L) ^ 13) :=
            mul_le_mul_of_nonneg_right hpX (by positivity)
        _ = 112 / 10 * (3 / 4) ^ 13 * (#X * (A * L ^ 13)) := by ring
        _ ≤ 112 / 10 * (3 / 4) ^ 13 * n := mul_le_mul_of_nonneg_left hX (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hn.le
    have h4 : (p * #Y : ℝ) * (A * (3 / 4 * L) ^ 13) ≤ 1 / 1000 * n := by
      have h5 : n = n ^ ((33 : ℝ) / 100) * n ^ ((4 : ℝ) / 100) * n ^ ((63 : ℝ) / 100) := by
        rw [← rpow_add hn, ← rpow_add hn]
        norm_num
      calc _ ≤ (n ^ ((33 : ℝ) / 100) * (9 * (A' * (3 / 4 * L) ^ 8))) * (A * (3 / 4 * L) ^ 13) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul hp2 hY (Nat.cast_nonneg _) (by positivity)
        _ = 9 * (3 / 4) ^ 21 / 5120 * (n ^ ((33 : ℝ) / 100) * (A * A') * (5120 * L ^ 21)) := by ring
        _ ≤ 9 * (3 / 4) ^ 21 / 5120 * (n ^ ((33 : ℝ) / 100) * (32 * n ^ ((4 : ℝ) / 100)) *
              n ^ ((63 : ℝ) / 100)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hAA
              (by positivity)) hN.count (by positivity) (by positivity)) (by norm_num)
        _ = 9 * (3 / 4) ^ 21 / 5120 * 32 * n := by
            linear_combination (-(9 * (3 / 4) ^ 21 / 5120 * 32)) * h5
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hn.le
    refine le_of_mul_le_mul_left ?_ hp0
    calc _ ≤ p * ((#{x ∈ X | p ∣ x} + #Y) * (A * (3 / 4 * L) ^ 13)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hp0.le
      _ = _ := by ring
      _ ≤ 267 / 1000 * n + 1 / 1000 * n := add_le_add h3 h4
      _ ≤ _ := le_trans (by linarith) hlow
  have ratio {s : ℕ} (h1 : ((p * s : ℕ) : ℝ) ≤ n + n / L / 3 + 3 * M) :
      (s : ℝ) ≤ (3 + 1 / log N') * N' := by
    have h2 : 4 / 3 / L ≤ 1 / log (N' : ℝ) := by
      rw [div_le_div_iff₀ hL0 hl0]
      linarith
    have h3 : n / 3 - 3 * M ≤ p * (N' : ℝ) := by
      push_cast at ha hb
      rcases hor with h | h
      · rw [← h]; exact ha.1
      · rw [← h]; exact hb.1
    have h4 : n / L / L ≤ n / L / 2 := div_le_div_of_nonneg_left he0.le (by norm_num) hL
    refine le_of_mul_le_mul_left ?_ hp0
    push_cast at h1
    calc p * (s : ℝ) ≤ n + n / L / 3 + 3 * (n / L / 1000) := by linarith
      _ ≤ (3 + 4 / 3 / L) * (n / 3 - 3 * (n / L / 1000)) := by
          have e : (3 + 4 / 3 / L) * (n / 3 - 3 * (n / L / 1000)) =
              n + 4 / 9 * (n / L) - 9 / 1000 * (n / L) - 4 / 1000 * (n / L / L) := by ring
          rw [e]
          linarith
      _ ≤ (3 + 4 / 3 / L) * (p * N') := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (3 + 1 / log N') * (p * N') := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  obtain ⟨S, hS, hSx, hSc⟩ := ih N' hlt hroot a b hmina hminb (hor.imp id id) (ratio ha.2)
    (ratio hb.2) _ hcount
  refine ⟨S.image (p * ·), scale hpp.pos hS, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2, h3⟩ := hSx z hz
    have h4 : p * z ∉ X ∪ Y := fun h => h1 (mem_image.mpr
      ⟨p * z, mem_filter.mpr ⟨h, dvd_mul_right _ _⟩, Nat.mul_div_cancel_left z hpp.pos⟩)
    rw [mem_union, not_or] at h4
    refine ⟨h4.1, h4.2, ?_, ?_⟩
    · have h5 : log (N' : ℝ) ^ 4 ≤ (3 / 4 * L) ^ 4 := pow_le_pow_left₀ hl0.le hl1 4
      have h6 : c * (n / (31 / 10)) ≤ c * (p * N') := mul_le_mul_of_nonneg_left hlow hc.le
      have h7 : p * (c * N') ≤ p * (z * (3 / 4 * L) ^ 4) := mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg z))) hp0.le
      have h8 : 0 ≤ p * (z * L ^ 4) := by positivity
      have h9 : p * (z * (3 / 4 * L) ^ 4) = 81 / 256 * (p * (z * L ^ 4)) := by ring
      push_cast
      rw [h9] at h7
      linarith
    · calc 8 * (p * z) = p * (8 * z) := by ring
        _ ≤ p * N' := Nat.mul_le_mul_left p h3
        _ ≤ N := hhigh
  · calc (#(S.image (p * ·)) : ℝ) ≤ #S := by exact_mod_cast card_image_le
      _ ≤ A' * log (N' : ℝ) ^ 8 := hSc
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hl1 8) hA'.le

theorem fill_step {A A' c : ℝ} (hA : 0 < A) (hA' : 0 < A') (hc : 0 < c) {N : ℕ} (hN : Large N)
    (hAA : A * A' ≤ 32 * (N : ℝ) ^ ((4 : ℝ) / 100))
    (ih : ∀ N' < N, (N : ℝ) ^ ((1 : ℝ) / 2) ≤ N' → Fill A A' c N') : Fill A A' c N := by
  classical
  intro U V hNU hNV hUV hU hV X hX
  have hL := hN.two_le_log
  have hn : (0 : ℝ) < N := by
    rcases N.eq_zero_or_pos with rfl | h
    · norm_num at hL
    · exact_mod_cast h
  have hA13 : 0 < A * log (N : ℝ) ^ 13 := by positivity
  -- Only sides from `1` to `N` matter.
  let Y := {x ∈ X | 1 ≤ x ∧ x ≤ N}
  have hY : #Y * (A * log (N : ℝ) ^ 13) ≤ N := le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_filter_le _ _) hA13.le) hX
  obtain ⟨p, hpi, hp⟩ := three_primes hN (X := Y) fun x hx => (mem_filter.mp hx).2
  have hpp i := mem_primes (hp i).1
  have hM : ((p 0 * p 1 * p 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((99 : ℝ) / 100) := by
    have e : (N : ℝ) ^ ((99 : ℝ) / 100) =
        (N : ℝ) ^ ((33 : ℝ) / 100) * (N : ℝ) ^ ((33 : ℝ) / 100) * (N : ℝ) ^ ((33 : ℝ) / 100) := by
      rw [← rpow_add hn, ← rpow_add hn]
      norm_num
    rw [e]
    push_cast
    exact mul_le_mul (mul_le_mul (hpp 0).2.2 (hpp 1).2.2 (Nat.cast_nonneg _) (by positivity))
      (hpp 2).2.2 (Nat.cast_nonneg _) (by positivity)
  have hM1 : 1 ≤ p 0 * p 1 * p 2 :=
    Nat.mul_pos (Nat.mul_pos (hpp 0).1.pos (hpp 1).1.pos) (hpp 2).1.pos
  have hcut {U : ℕ} : ∃ u : Fin 3 → ℕ, N ≤ U → u 0 + u 1 + u 2 = U ∧ (∀ i r, r ≠ i → p r ∣ u i) ∧
      ∀ i, U / 3 ≤ u i + 2 * (p 0 * p 1 * p 2) ∧ u i ≤ U / 3 + p 0 * p 1 * p 2 + 2 := by
    by_cases h : N ≤ U
    · obtain ⟨u, hu⟩ := exists_cut (fun i => (hpp i).1) hpi (U := U) <| by
        have h1 : 1000 * 2 * ((p 0 * p 1 * p 2 : ℕ) : ℝ) ≤ N :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) hM (Nat.cast_nonneg _)
            (by positivity)).trans hN.prod
        have h2 : 1000 * 2 * (p 0 * p 1 * p 2) ≤ N := by exact_mod_cast h1
        omega
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨u, hu⟩ := hcut (U := U)
  obtain ⟨v, hv⟩ := hcut (U := V)
  obtain ⟨hu1, hu2, hu3⟩ := hu hNU
  obtain ⟨hv1, hv2, hv3⟩ := hv hNV
  generalize hMdef : p 0 * p 1 * p 2 = M at hM hM1 hu3 hv3
  have hMn : 1000 * log (N : ℝ) * M ≤ N :=
    (mul_le_mul_of_nonneg_left hM (by positivity)).trans hN.prod
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have bounds {U u : ℕ} (hNU : N ≤ U) (hU : (U : ℝ) ≤ (3 + 1 / log N) * N)
      (h : U / 3 ≤ u + 2 * M ∧ u ≤ U / 3 + M + 2) :=
    part_bounds (n := N) (L := log N) (M := M) (U := U) (u := u) hn hL hM1' hMn
      (by exact_mod_cast hNU) hU
      (by
        have h1 : U ≤ 3 * (u + 2 * M) + 3 := by omega
        have h1 : (U : ℝ) ≤ 3 * (u + 2 * M) + 3 := by exact_mod_cast h1
        linarith)
      (by
        have h1 : 3 * u ≤ U + 3 * M + 6 := by omega
        have h1 : 3 * (u : ℝ) ≤ U + 3 * M + 6 := by exact_mod_cast h1
        linarith)
  have hML := (bounds hNU hU (hu3 0)).2.2.1
  have small {U u : ℕ} (h : U = N) (h' : u ≤ U / 3 + M + 2) : u ≤ N := by
    have h1 : 1000 * 2 * (M : ℝ) ≤ N :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hMn
    have h1 : 1000 * 2 * M ≤ N := by exact_mod_cast h1
    omega
  obtain ⟨S, hS, hd⟩ := fill_all (ι := Fin 3 × Fin 3) (t := A' * (3 / 4 * log N) ^ 8)
    (T := fun i S => TilesRect (u i.1) (v i.2) S ∧ ∀ x ∈ S, x ∉ Y ∧ c * N ≤ x * log N ^ 4 ∧
      8 * x ≤ N) (by positivity) <| by
    rintro ⟨i, j⟩ Z hZ
    obtain ⟨r, hri, hrj⟩ : ∃ r : Fin 3, r ≠ i ∧ r ≠ j := by
      revert i j
      decide
    obtain ⟨a, ha⟩ := hu2 i r hri
    obtain ⟨b, hb⟩ := hv2 j r hrj
    have h1 := bounds hNU hU (hu3 i)
    have h2 := bounds hNV hV (hv3 j)
    have h3 : u i ≤ N ∨ v j ≤ N := hUV.imp (fun h => small h (hu3 i).2) fun h => small h (hv3 j).2
    rw [ha] at h1 h3
    rw [hb] at h2 h3
    obtain ⟨S, s1, s2, s3⟩ := fill_cell hA hA' hN hAA hc ih (hp r).1 hML ⟨h1.1, h1.2.1⟩
      ⟨h2.1, h2.2.1⟩ h3 hY (hp r).2 (Y := Z) (by simpa using hZ)
    dsimp only
    rw [ha, hb]
    exact ⟨S, ⟨s1, fun x hx => ⟨(s2 x hx).1, (s2 x hx).2.2⟩⟩, s3, fun x hx => (s2 x hx).2.1⟩
  refine ⟨univ.biUnion S, ?_, ?_, ?_⟩
  · have := grid (cut_three u) (cut_three v) (fun i => (hS i).1.1) hd
    rwa [hu1, hv1] at this
  · intro x hx
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hx
    obtain ⟨h1, h2, h3⟩ := (hS i).1.2 x hi
    obtain ⟨_, _, hpos, -⟩ := (hS i).1.1
    exact ⟨fun h => h1 (mem_filter.mpr ⟨h, (hpos x hi).1, by omega⟩), h2, h3⟩
  · have hL8 : 0 ≤ A' * log (N : ℝ) ^ 8 := by positivity
    calc (#(univ.biUnion S) : ℝ) ≤ ∑ i, (#(S i) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i : Fin 3 × Fin 3, A' * (3 / 4 * log N) ^ 8 := sum_le_sum fun i _ => (hS i).2
      _ = 9 * (3 / 4) ^ 8 * (A' * log N ^ 8) := by simp; ring
      _ ≤ 1 * (A' * log N ^ 8) := mul_le_mul_of_nonneg_right (by norm_num) hL8
      _ = _ := one_mul _

end StrongFilling
