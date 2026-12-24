module

public import MoreTilings.Board
import Mathlib.Tactic

/-!
# Theorem E: the squares `1, …, n` in the smallest possible square

For every `ε > 0` and all large `n`, every square of side `L ≥ (1 + ε) n^(3/2) / √3` is tiled by
different squares, among them `1, …, n`. This file chooses the parameters of `exists_board`.

With `t = n^(1/10)` and `w = L^(1/100)` they are `T ≈ t⁹`, `k ≈ t³ / 2` and `N ≈ w⁶⁹`. The blocks
are used only if `n > L^(3/5)`. For larger `L` every side gets its own cell.
-/

@[expose] public section

namespace MoreTilings
open Finset SquareTilings

/-- `1² + … + (m - 1)² ≤ m³ / 3`. -/
theorem sum_sq_le (m : ℕ) : 3 * ∑ i ∈ range m, i ^ 2 ≤ m ^ 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
    rw [sum_range_succ]
    omega

/-- The squares of sides `k l` have at most the area of the consecutive squares in the blocks. -/
theorem sum_blocks_le (k T J : ℕ) :
    ∑ j ∈ range J, (k * (T + j * k ^ 2)) ^ 2 ≤ ∑ i ∈ range (T + J * k ^ 2), i ^ 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, show T + (J + 1) * k ^ 2 = T + J * k ^ 2 + k ^ 2 by ring, sum_range_add]
    refine Nat.add_le_add ih ?_
    calc
      (k * (T + J * k ^ 2)) ^ 2 = ∑ _i ∈ range (k ^ 2), (T + J * k ^ 2) ^ 2 := by simp; ring
      _ ≤ _ := sum_le_sum fun i _ => Nat.pow_le_pow_left (Nat.le_add_right _ _) 2

/-- Constants are absorbed by a power of a large number. -/
theorem absorb {C w : ℝ} (a m : ℕ) (hw : 0 ≤ w) (h : C ≤ w ^ m) : C * w ^ a ≤ w ^ (a + m) := by
  rw [pow_add, mul_comm (w ^ a)]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hw a)

/-- `(u + v)² ≤ (1 + δ) u² + (1 + 1/δ) v²`. -/
theorem sq_add_le {δ : ℝ} (hδ : 0 < δ) (u v : ℝ) :
    (u + v) ^ 2 ≤ (1 + δ) * u ^ 2 + (1 + 1 / δ) * v ^ 2 := by
  have h : 0 ≤ δ * (u - v / δ) ^ 2 := by positivity
  have e : δ * (u - v / δ) ^ 2 = δ * u ^ 2 - 2 * u * v + 1 / δ * v ^ 2 := by
    field_simp
    ring
  nlinarith

/-- The bounds on `t = n^(1/10)` and `w = L^(1/100)` from which everything else follows. -/
structure Scales (δ t w : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 8
  large_t : 2000 ^ 4 ≤ t
  large_w : 2000 ^ 4 ≤ w
  mul_t : 1000 ≤ δ * t
  mul_w : 1000 ≤ δ * w
  sq_mul_w : 12800 ≤ δ ^ 2 * w
  cube : t ^ 3 ≤ 2 * w ^ 20
  le_pow : t ≤ w ^ 7
  area : t ^ 30 / 3 ≤ (1 - 8 * δ) * w ^ 200

theorem exists_scales {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8) (K : ℕ) :
    ∃ W : ℝ, ∀ t w : ℝ, W ≤ t → 0 ≤ w → t ^ 30 / 3 ≤ (1 - 8 * δ) * w ^ 200 →
      Scales δ t w ∧ (K : ℝ) ≤ t ∧ (K : ℝ) ≤ w := by
  obtain ⟨V, h1, h2, h3, h4⟩ : ∃ V : ℝ, 2000 ^ 4 ≤ V ∧ 1000 / δ ≤ V ∧ 12800 / δ ^ 2 ≤ V ∧ K ≤ V :=
    ⟨max (max (2000 ^ 4) (1000 / δ)) (max (12800 / δ ^ 2) K),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) h1
  have hV1 : 1 ≤ V := le_trans (by norm_num) h1
  refine ⟨2 * V ^ 7, fun t w ht hw harea => ?_⟩
  have hVt : V ≤ t := by
    have : V ≤ V ^ 7 := le_self_pow₀ hV1 (by norm_num)
    linarith
  have ht0 : 0 ≤ t := hV0.le.trans hVt
  have htw : t ^ 30 ≤ 3 * w ^ 200 := by
    have : (1 - 8 * δ) * w ^ 200 ≤ 1 * w ^ 200 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hVw : V ≤ w := by
    refine (pow_le_pow_iff_left₀ hV0.le hw (by norm_num : 200 ≠ 0)).1 ?_
    have g1 : (2 * V ^ 7) ^ 30 ≤ t ^ 30 := pow_le_pow_left₀ (by positivity) ht 30
    have g2 : 3 * V ^ 200 ≤ (2 * V ^ 7) ^ 30 := by
      have : (1 : ℝ) ≤ V ^ 10 := one_le_pow₀ hV1
      calc
        3 * V ^ 200 ≤ 2 ^ 30 * V ^ 10 * V ^ 200 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * V ^ 7) ^ 30 := by ring
    linarith
  have hcube : t ^ 3 ≤ 2 * w ^ 20 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 10 ≠ 0)).1 ?_
    calc
      (t ^ 3) ^ 10 = t ^ 30 := by ring
      _ ≤ 3 * w ^ 200 := htw
      _ ≤ 2 ^ 10 * w ^ 200 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 * w ^ 20) ^ 10 := by ring
  have mul_ge {x : ℝ} (hx : V ≤ x) : 1000 ≤ δ * x := by
    have := h2.trans hx
    rwa [div_le_iff₀ hδ, mul_comm] at this
  refine ⟨⟨hδ, hδ1.le, h1.trans hVt, h1.trans hVw, mul_ge hVt, mul_ge hVw, ?_, hcube, ?_, harea⟩,
    h4.trans hVt, h4.trans hVw⟩
  · have := h3.trans hVw
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  · refine (pow_le_pow_iff_left₀ ht0 (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
    calc
      t ^ 3 ≤ 2 * w ^ 20 := hcube
      _ ≤ w ^ (20 + 1) := absorb 20 1 hw (by linarith)
      _ = (w ^ 7) ^ 3 := by ring

namespace Scales
variable {δ t w : ℝ} (hS : Scales δ t w)
include hS

theorem one_le_t : 1 ≤ t := le_trans (by norm_num) hS.large_t

theorem one_le_w : 1 ≤ w := le_trans (by norm_num) hS.large_w

theorem t_nonneg : 0 ≤ t := zero_le_one.trans hS.one_le_t

theorem w_nonneg : 0 ≤ w := zero_le_one.trans hS.one_le_w

theorem pow_nine : t ^ 9 ≤ 8 * w ^ 60 := by
  calc
    t ^ 9 = (t ^ 3) ^ 3 := by ring
    _ ≤ (2 * w ^ 20) ^ 3 := pow_le_pow_left₀ (pow_nonneg hS.t_nonneg 3) hS.cube 3
    _ = 8 * w ^ 60 := by ring

theorem pow_thirteen : t ^ 13 ≤ 16 * w ^ 87 := by
  calc
    t ^ 13 = (t ^ 3) ^ 4 * t := by ring
    _ ≤ (2 * w ^ 20) ^ 4 * w ^ 7 :=
      mul_le_mul (pow_le_pow_left₀ (pow_nonneg hS.t_nonneg 3) hS.cube 4) hS.le_pow hS.t_nonneg
        (by have := hS.w_nonneg; positivity)
    _ = 16 * w ^ 87 := by ring

theorem pow_four : t ^ 4 ≤ 2 * w ^ 27 := by
  calc
    t ^ 4 = t ^ 3 * t := by ring
    _ ≤ 2 * w ^ 20 * w ^ 7 :=
      mul_le_mul hS.cube hS.le_pow hS.t_nonneg (by have := hS.w_nonneg; positivity)
    _ = 2 * w ^ 27 := by ring

theorem pow_thirty : t ^ 30 ≤ 3 * w ^ 200 := by
  have h1 := hS.pos
  have h2 := hS.w_nonneg
  have : (1 - 8 * δ) * w ^ 200 ≤ 1 * w ^ 200 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith [hS.area]

end Scales

/-- The parameters of `exists_board` and their sizes. `J` is the number of blocks. -/
structure Params (δ t w : ℝ) (n L T k N J : ℕ) : Prop extends Scales δ t w where
  t_pow : t ^ 10 = n
  w_pow : w ^ 100 = L
  T_ge : t ^ 9 ≤ T
  T_le : (T : ℝ) ≤ 2 * t ^ 9
  N_ge : w ^ 69 ≤ N
  N_le : (N : ℝ) ≤ 2 * w ^ 69
  k_le : (k : ℝ) ≤ t ^ 3
  J_le : (J : ℝ) ≤ 32 * t ^ 4
  blocks : T + J * k ^ 2 ≤ n + 1
  left : ((n - J * k ^ 2 : ℕ) : ℝ) ≤ 24 * w ^ 60
  large : J = 0 ∨ N ≤ k * T

theorem ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le
  linarith

theorem Scales.exists_params {δ t w : ℝ} (hS : Scales δ t w) {n L : ℕ} (htn : t ^ 10 = n)
    (hwL : w ^ 100 = L) : ∃ T k N J : ℕ, Odd k ∧ Params δ t w n L T k N J := by
  have h1t := hS.one_le_t
  have h1w := hS.one_le_w
  have ht0 := hS.t_nonneg
  have hw0 := hS.w_nonneg
  have h9 : 1 ≤ t ^ 9 := one_le_pow₀ h1t
  obtain ⟨T, hT, hT'⟩ : ∃ T : ℕ, t ^ 9 ≤ T ∧ (T : ℝ) ≤ 2 * t ^ 9 :=
    ⟨⌈t ^ 9⌉₊, Nat.le_ceil _, ceil_le_two_mul h9⟩
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, w ^ 69 ≤ N ∧ (N : ℝ) ≤ 2 * w ^ 69 :=
    ⟨⌈w ^ 69⌉₊, Nat.le_ceil _, ceil_le_two_mul (one_le_pow₀ h1w)⟩
  obtain ⟨k, hko, hk, hk'⟩ : ∃ k : ℕ, Odd k ∧ t ^ 3 / 4 ≤ k ∧ (k : ℝ) ≤ t ^ 3 := by
    have h1 : t ≤ t ^ 3 := le_self_pow₀ h1t (by norm_num)
    have h2 := hS.large_t
    have h3 := Nat.lt_floor_add_one (t ^ 3 / 4)
    have h4 := Nat.floor_le (by positivity : 0 ≤ t ^ 3 / 4)
    refine ⟨2 * ⌊t ^ 3 / 4⌋₊ + 1, ⟨_, rfl⟩, ?_, ?_⟩ <;> push_cast <;> linarith
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hkpos : 0 < k ^ 2 := pow_pos (by exact_mod_cast hk0) 2
  have hTn : T ≤ n := by
    have h1 : 2 * t ^ 9 ≤ t ^ (9 + 1) := absorb 9 1 ht0 (by linarith [hS.large_t])
    have : (T : ℝ) ≤ n := by rw [← htn]; exact hT'.trans h1
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n := by rw [← htn]; exact one_le_pow₀ h1t
  by_cases h : (n : ℝ) ≤ w ^ 60
  · refine ⟨T, k, N, 0, hko, ⟨hS, htn, hwL, hT, hT', hN, hN', hk', ?_, by omega, ?_, Or.inl rfl⟩⟩
    · rw [Nat.cast_zero]
      positivity
    · have : 0 ≤ w ^ 60 := by positivity
      rw [Nat.zero_mul, Nat.sub_zero]
      linarith
  · have hJ := Nat.div_mul_le_self (n + 1 - T) (k ^ 2)
    have hJ' := Nat.lt_div_mul_add (a := n + 1 - T) hkpos
    refine ⟨T, k, N, (n + 1 - T) / k ^ 2, hko,
      ⟨hS, htn, hwL, hT, hT', hN, hN', hk', ?_, by omega, ?_, Or.inr ?_⟩⟩
    · generalize (n + 1 - T) / k ^ 2 = J at hJ
      have h1 : (J : ℝ) * k ^ 2 ≤ 2 * t ^ 10 := by
        have h2 : J * k ^ 2 ≤ n + 1 := by omega
        have h3 : (J : ℝ) * k ^ 2 ≤ n + 1 := by exact_mod_cast h2
        rw [htn]
        linarith
      have h2 : (t ^ 3 / 4) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (t ^ 3 / 4) ^ 2)
      calc
        (J : ℝ) * (t ^ 3 / 4) ^ 2 ≤ J * k ^ 2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ 2 * t ^ 10 := h1
        _ = 32 * t ^ 4 * (t ^ 3 / 4) ^ 2 := by ring
    · generalize (n + 1 - T) / k ^ 2 = J at hJ hJ'
      have h3 : n - J * k ^ 2 ≤ T + k ^ 2 := by omega
      have h4 : ((n - J * k ^ 2 : ℕ) : ℝ) ≤ T + (k : ℝ) ^ 2 := by exact_mod_cast h3
      have h5 : (k : ℝ) ^ 2 ≤ t ^ 9 := by
        calc
          (k : ℝ) ^ 2 ≤ (t ^ 3) ^ 2 := pow_le_pow_left₀ hk0.le hk' 2
          _ = t ^ 6 := by ring
          _ ≤ t ^ 9 := pow_le_pow_right₀ h1t (by norm_num)
      have h6 := hS.pow_nine
      linarith
    · have h1 : w ^ 6 ≤ t := by
        refine (pow_le_pow_iff_left₀ (by positivity) ht0 (by norm_num : 10 ≠ 0)).1 ?_
        calc
          (w ^ 6) ^ 10 = w ^ 60 := by ring
          _ ≤ (n : ℝ) := (not_le.1 h).le
          _ = t ^ 10 := htn.symm
      have h2 : (N : ℝ) ≤ k * T := by
        calc
          (N : ℝ) ≤ 2 * w ^ 69 := hN'
          _ ≤ w ^ 72 / 4 := by
            have g1 : 8 * w ^ 69 ≤ w ^ 70 := absorb 69 1 hw0 (by linarith [hS.large_w])
            have g2 : w ^ 70 ≤ w ^ 72 := pow_le_pow_right₀ h1w (by norm_num)
            linarith
          _ = (w ^ 6) ^ 12 / 4 := by ring
          _ ≤ t ^ 12 / 4 := by
            have := pow_le_pow_left₀ (by positivity) h1 12
            linarith
          _ = t ^ 3 / 4 * t ^ 9 := by ring
          _ ≤ k * T := mul_le_mul hk hT (by positivity) hk0.le
      exact_mod_cast h2

namespace Params
variable {δ t w : ℝ} {n L T k N J : ℕ} (hP : Params δ t w n L T k N J)
include hP

theorem T_pos : (0 : ℝ) < T :=
  lt_of_lt_of_le (pow_pos (zero_lt_one.trans_le hP.one_le_t) 9) hP.T_ge

theorem N_pos : (0 : ℝ) < N :=
  lt_of_lt_of_le (pow_pos (zero_lt_one.trans_le hP.one_le_w) 69) hP.N_ge

theorem kn_le : (k : ℝ) * n ≤ t ^ 13 := by
  calc
    (k : ℝ) * n ≤ t ^ 3 * t ^ 10 := by
      rw [hP.t_pow]
      exact mul_le_mul_of_nonneg_right hP.k_le (Nat.cast_nonneg _)
    _ = t ^ 13 := by ring

/-- The margins of all blocks can be filled at scale `T`. -/
theorem fill_T : (65 * (J * (32 * (k * n) / T + 257))) ^ 25 ≤ T ^ 24 := by
  have ht0 := hP.t_nonneg
  have hq : ((32 * (k * n) / T + 257 : ℕ) : ℝ) ≤ 64 * t ^ 4 := by
    have h1 : ((32 * (k * n) / T : ℕ) : ℝ) ≤ 32 * t ^ 4 := by
      refine Nat.cast_div_le.trans ((div_le_iff₀ hP.T_pos).2 ?_)
      push_cast
      calc
        32 * ((k : ℝ) * n) ≤ 32 * t ^ 13 := mul_le_mul_of_nonneg_left hP.kn_le (by norm_num)
        _ = 32 * t ^ 4 * t ^ 9 := by ring
        _ ≤ 32 * t ^ 4 * T := mul_le_mul_of_nonneg_left hP.T_ge (by positivity)
    have h2 : t ≤ t ^ 4 := le_self_pow₀ hP.one_le_t (by norm_num)
    have h3 := hP.large_t
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith
  generalize 32 * (k * n) / T + 257 = q at hq
  have h1 : (65 * (J * q) : ℝ) ≤ 2000 ^ 2 * t ^ 8 := by
    calc
      (65 * (J * q) : ℝ) ≤ 65 * (32 * t ^ 4 * (64 * t ^ 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul hP.J_le hq (Nat.cast_nonneg _) (by positivity)
      _ = 133120 * t ^ 8 := by ring
      _ ≤ 2000 ^ 2 * t ^ 8 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h2 : (65 * (J * q) : ℝ) ^ 25 ≤ (T : ℝ) ^ 24 := by
    calc
      (65 * (J * q) : ℝ) ^ 25 ≤ (2000 ^ 2 * t ^ 8) ^ 25 := pow_le_pow_left₀ (by positivity) h1 25
      _ = 2000 ^ 50 * t ^ 200 := by ring
      _ ≤ t ^ (200 + 16) := by
        refine absorb 200 16 ht0 ?_
        calc
          (2000 : ℝ) ^ 50 ≤ (2000 ^ 4) ^ 16 := by norm_num
          _ ≤ t ^ 16 := pow_le_pow_left₀ (by norm_num) hP.large_t 16
      _ = (t ^ 9) ^ 24 := by ring
      _ ≤ (T : ℝ) ^ 24 := pow_le_pow_left₀ (by positivity) hP.T_ge 24
  exact_mod_cast h2

/-- The number of cells at scale `N`. -/
theorem cells : ((65 * ((L / N + 1) ^ 2 + (n - J * k ^ 2)) : ℕ) : ℝ) ≤ 2000 * w ^ 62 := by
  have hw0 := hP.w_nonneg
  have h1 : ((L / N : ℕ) : ℝ) ≤ w ^ 31 := by
    refine Nat.cast_div_le.trans ((div_le_iff₀ hP.N_pos).2 ?_)
    calc
      (L : ℝ) = w ^ 31 * w ^ 69 := by rw [← hP.w_pow]; ring
      _ ≤ w ^ 31 * N := mul_le_mul_of_nonneg_left hP.N_ge (by positivity)
  have h2 : 1 ≤ w ^ 31 := one_le_pow₀ hP.one_le_w
  have h3 : (((L / N : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * w ^ 62 := by
    calc
      (((L / N : ℕ) : ℝ) + 1) ^ 2 ≤ (2 * w ^ 31) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * w ^ 62 := by ring
  have h4 : w ^ 60 ≤ w ^ 62 := pow_le_pow_right₀ hP.one_le_w (by norm_num)
  have h5 := hP.left
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith

/-- The cells at scale `N` can be filled. -/
theorem fill_N : (65 * ((L / N + 1) ^ 2 + (n - J * k ^ 2))) ^ 25 ≤ N ^ 24 := by
  have hw0 := hP.w_nonneg
  have h := hP.cells
  generalize 65 * ((L / N + 1) ^ 2 + (n - J * k ^ 2)) = m at h
  have h1 : (m : ℝ) ^ 25 ≤ (N : ℝ) ^ 24 := by
    calc
      (m : ℝ) ^ 25 ≤ (2000 * w ^ 62) ^ 25 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 25
      _ = 2000 ^ 25 * w ^ 1550 := by ring
      _ ≤ w ^ (1550 + 8) := by
        refine absorb 1550 8 hw0 ?_
        calc
          (2000 : ℝ) ^ 25 ≤ (2000 ^ 4) ^ 8 := by norm_num
          _ ≤ w ^ 8 := pow_le_pow_left₀ (by norm_num) hP.large_w 8
      _ ≤ w ^ (69 * 24) := pow_le_pow_right₀ hP.one_le_w (by norm_num)
      _ = (w ^ 69) ^ 24 := pow_mul _ _ _
      _ ≤ (N : ℝ) ^ 24 := pow_le_pow_left₀ (by positivity) hP.N_ge 24
  exact_mod_cast h1

theorem four_mul_le : 4 * n ≤ N := by
  have hw0 := hP.w_nonneg
  have ht0 := hP.t_nonneg
  have h1 : 4 * t ^ 10 ≤ w ^ 69 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
    calc
      (4 * t ^ 10) ^ 3 = 64 * t ^ 30 := by ring
      _ ≤ 192 * w ^ 200 := by linarith [hP.pow_thirty]
      _ ≤ w ^ (200 + 7) := by
        refine absorb 200 7 hw0 ?_
        have : w ≤ w ^ 7 := le_self_pow₀ hP.one_le_w (by norm_num)
        linarith [hP.large_w]
      _ = (w ^ 69) ^ 3 := by ring
  have h2 : (4 * n : ℝ) ≤ N := by rw [← hP.t_pow]; exact h1.trans hP.N_ge
  exact_mod_cast h2

/-- The new sides are larger than `n`. -/
theorem pow_lt : n ^ 1000 < N ^ 995 := by
  have hw0 := hP.w_nonneg
  have ht0 := hP.t_nonneg
  have h1 : (n : ℝ) ^ 6 ≤ w ^ 401 := by
    calc
      (n : ℝ) ^ 6 = (t ^ 30) ^ 2 := by rw [← hP.t_pow]; ring
      _ ≤ (3 * w ^ 200) ^ 2 := pow_le_pow_left₀ (by positivity) hP.pow_thirty 2
      _ = 9 * w ^ 400 := by ring
      _ ≤ w ^ (400 + 1) := absorb 400 1 hw0 (by linarith [hP.large_w])
  have h2 : ((n : ℝ) ^ 1000) ^ 6 < ((N : ℝ) ^ 995) ^ 6 := by
    calc
      ((n : ℝ) ^ 1000) ^ 6 = ((n : ℝ) ^ 6) ^ 1000 := pow_right_comm _ _ _
      _ ≤ (w ^ 401) ^ 1000 := pow_le_pow_left₀ (by positivity) h1 1000
      _ = w ^ (401 * 1000) := (pow_mul _ _ _).symm
      _ < w ^ (69 * 995 * 6) :=
        pow_lt_pow_right₀ (by linarith [hP.large_w]) (by norm_num)
      _ = ((w ^ 69) ^ 995) ^ 6 := by rw [pow_mul, pow_mul]
      _ ≤ ((N : ℝ) ^ 995) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hP.N_ge 995) 6
  have h3 := lt_of_pow_lt_pow_left₀ 6 (by positivity) h2
  exact_mod_cast h3

/-- The blocks and cells are packed into a square whose side is almost `L`. -/
theorem exists_free : ∃ d, L / N = (k * n + 16 * T) / N + 2 + d + 1 ∧
    (1 - δ) * w ^ 100 ≤ (d : ℝ) * N := by
  have h1w := hP.one_le_w
  have hw0 := hP.w_nonneg
  have hδ := hP.pos
  have hNpos : 0 < N := by exact_mod_cast hP.N_pos
  have hs : (((k * n + 16 * T) / N : ℕ) : ℝ) * N ≤ k * n + 16 * T := by
    exact_mod_cast Nat.div_mul_le_self (k * n + 16 * T) N
  have hL : (L : ℝ) ≤ (L / N : ℕ) * N + N := by
    exact_mod_cast (Nat.lt_div_mul_add (a := L) hNpos).le
  generalize (k * n + 16 * T) / N = s at hs ⊢
  generalize L / N = m at hL ⊢
  have hsmall : t ^ 13 + 32 * t ^ 9 + 8 * w ^ 69 ≤ δ * w ^ 100 := by
    have h1 := hP.pow_thirteen
    have h2 := hP.pow_nine
    have h3 : w ^ 60 ≤ w ^ 87 := pow_le_pow_right₀ h1w (by norm_num)
    have h4 : w ^ 69 ≤ w ^ 87 := pow_le_pow_right₀ h1w (by norm_num)
    have h5 : 1000 * w ^ 87 ≤ δ * w ^ 100 := by
      calc
        1000 * w ^ 87 ≤ δ * w * w ^ 87 := mul_le_mul_of_nonneg_right hP.mul_w (by positivity)
        _ = δ * w ^ 88 := by ring
        _ ≤ δ * w ^ 100 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1w (by norm_num)) hδ.le
    have h6 : 0 ≤ w ^ 87 := by positivity
    linarith
  have hfree : (1 - δ) * w ^ 100 ≤ ((m : ℝ) - 3 - s) * N := by
    have h1 := hP.kn_le
    have h2 := hP.T_le
    have h3 := hP.N_le
    have h4 := hP.w_pow
    have h5 : ((m : ℝ) - 3 - s) * N = m * N - 3 * N - s * N := by ring
    have h6 : (1 - δ) * w ^ 100 = L - δ * w ^ 100 := by rw [← h4]; ring
    rw [h5, h6]
    linarith
  have h1 : 0 < (1 - δ) * w ^ 100 := mul_pos (by linarith [hP.le]) (by positivity)
  have h2 := (mul_pos_iff_of_pos_right hP.N_pos).1 (h1.trans_le hfree)
  have h3 : s + 3 < m := by
    have : (s : ℝ) + 3 < m := by linarith
    exact_mod_cast this
  refine ⟨m - 3 - s, by omega, hfree.trans (le_of_eq ?_)⟩
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat]

/-- The packed squares have total area at most `(d N)²`. -/
theorem area_le {d : ℕ} (hd : (1 - δ) * w ^ 100 ≤ (d : ℝ) * N) :
    ∑ j ∈ range J, ((k * (T + j * k ^ 2) + 16 * T) / N + 2) ^ 2 + (n - J * k ^ 2) ≤ d ^ 2 := by
  have h1w := hP.one_le_w
  have hw0 := hP.w_nonneg
  have ht0 := hP.t_nonneg
  have hδ := hP.pos
  have hδ1 := hP.le
  have hN0 := hP.N_pos
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 16 * T + 2 * N := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hv1 : v ≤ 5 * w ^ 69 := by
    have h1 : 256 * w ^ 60 ≤ w ^ (60 + 9) := by
      refine absorb 60 9 hw0 ?_
      have : w ≤ w ^ 9 := le_self_pow₀ h1w (by norm_num)
      linarith [hP.large_w]
    have h2 : w ^ (60 + 9) = w ^ 69 := by norm_num
    linarith [hP.T_le, hP.N_le, hP.pow_nine]
  have hterm (j : ℕ) : ((((k * (T + j * k ^ 2) + 16 * T) / N + 2 : ℕ) : ℝ) * N) ^ 2 ≤
      (1 + δ) * ((k * (T + j * k ^ 2) : ℕ) : ℝ) ^ 2 + (1 + 1 / δ) * v ^ 2 := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_add_le hδ _ _)
    have h1 := Nat.div_mul_le_self (k * (T + j * k ^ 2) + 16 * T) N
    generalize k * (T + j * k ^ 2) = b at h1 ⊢
    have h2 : (((b + 16 * T) / N : ℕ) : ℝ) * N ≤ b + 16 * T := by exact_mod_cast h1
    rw [Nat.cast_add, add_mul, hv, Nat.cast_ofNat]
    linarith
  -- the main term
  have hmain : ((∑ j ∈ range J, (k * (T + j * k ^ 2)) ^ 2 : ℕ) : ℝ) ≤
      (1 + δ) * ((1 - 8 * δ) * w ^ 200) := by
    have h1 : 3 * ∑ j ∈ range J, (k * (T + j * k ^ 2)) ^ 2 ≤ (n + 1) ^ 3 :=
      (Nat.mul_le_mul_left 3 (sum_blocks_le k T J)).trans
        ((sum_sq_le _).trans (Nat.pow_le_pow_left hP.blocks 3))
    have h2 : (3 : ℝ) * ((∑ j ∈ range J, (k * (T + j * k ^ 2)) ^ 2 : ℕ) : ℝ) ≤
        ((n : ℝ) + 1) ^ 3 := by exact_mod_cast h1
    have h3 : ((n : ℝ) + 1) ^ 3 ≤ (1 + δ) * t ^ 30 := by
      have h4 : t ≤ n := by rw [← hP.t_pow]; exact le_self_pow₀ hP.one_le_t (by norm_num)
      have h5 : 7 ≤ δ * n := by
        linarith [hP.mul_t, mul_le_mul_of_nonneg_left h4 hδ.le]
      have hn1 : (1 : ℝ) ≤ n := hP.one_le_t.trans h4
      have h6 : (n : ℝ) ≤ n ^ 2 := le_self_pow₀ hn1 (by norm_num)
      have h7 : 7 * (n : ℝ) ^ 2 ≤ δ * n * n ^ 2 := mul_le_mul_of_nonneg_right h5 (by positivity)
      calc
        ((n : ℝ) + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
        _ ≤ n ^ 3 + δ * n * n ^ 2 := by linarith
        _ = (1 + δ) * t ^ 30 := by rw [← hP.t_pow]; ring
    have h4 := mul_le_mul_of_nonneg_left hP.area (by linarith : 0 ≤ 1 + δ)
    linarith
  -- the margins
  have hmargin : (J : ℝ) * ((1 + 1 / δ) * v ^ 2) ≤ δ / 4 * w ^ 200 := by
    have h1 : (J : ℝ) ≤ 64 * w ^ 27 := by linarith [hP.J_le, hP.pow_four]
    have h2 : 1 + 1 / δ ≤ 2 / δ := by
      have : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      rw [show 2 / δ = 1 / δ + 1 / δ by ring]
      linarith
    have h3 : v ^ 2 ≤ (5 * w ^ 69) ^ 2 := pow_le_pow_left₀ hv0 hv1 2
    have h4 : 3200 / δ ≤ δ / 4 * w := by
      have h5 : δ / 4 * w * δ = δ ^ 2 * w / 4 := by ring
      rw [div_le_iff₀ hδ, h5]
      linarith [hP.sq_mul_w]
    calc
      (J : ℝ) * ((1 + 1 / δ) * v ^ 2) ≤ 64 * w ^ 27 * (2 / δ * (5 * w ^ 69) ^ 2) := by
        refine mul_le_mul h1 ?_ (by positivity) (by positivity)
        exact mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = 3200 / δ * w ^ 165 := by ring
      _ ≤ δ / 4 * w * w ^ 165 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = δ / 4 * w ^ 166 := by ring
      _ ≤ δ / 4 * w ^ 200 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1w (by norm_num)) (by positivity)
  -- the single sides
  have hsingle : ((n - J * k ^ 2 : ℕ) : ℝ) * (N : ℝ) ^ 2 ≤ δ / 4 * w ^ 200 := by
    have h1 : (N : ℝ) ^ 2 ≤ (2 * w ^ 69) ^ 2 := pow_le_pow_left₀ hN0.le hP.N_le 2
    have h2 : 96 ≤ δ / 4 * w := by linarith [hP.mul_w]
    calc
      ((n - J * k ^ 2 : ℕ) : ℝ) * (N : ℝ) ^ 2 ≤ 24 * w ^ 60 * (2 * w ^ 69) ^ 2 :=
        mul_le_mul hP.left h1 (by positivity) (by positivity)
      _ = 96 * w ^ 198 := by ring
      _ ≤ δ / 4 * w * w ^ 198 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = δ / 4 * w ^ 199 := by ring
      _ ≤ δ / 4 * w ^ 200 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1w (by norm_num)) (by positivity)
  have hblocks : ((∑ j ∈ range J, ((k * (T + j * k ^ 2) + 16 * T) / N + 2) ^ 2 : ℕ) : ℝ) *
      (N : ℝ) ^ 2 ≤ (1 + δ) * ((∑ j ∈ range J, (k * (T + j * k ^ 2)) ^ 2 : ℕ) : ℝ) +
        J * ((1 + 1 / δ) * v ^ 2) := by
    rw [Nat.cast_sum, Nat.cast_sum, sum_mul, mul_sum]
    calc
      _ ≤ ∑ j ∈ range J, ((1 + δ) * (((k * (T + j * k ^ 2)) ^ 2 : ℕ) : ℝ) +
          (1 + 1 / δ) * v ^ 2) := sum_le_sum fun j _ => by
        rw [Nat.cast_pow, ← mul_pow, Nat.cast_pow]
        exact hterm j
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hsum : ((∑ j ∈ range J, ((k * (T + j * k ^ 2) + 16 * T) / N + 2) ^ 2 +
      (n - J * k ^ 2) : ℕ) : ℝ) * (N : ℝ) ^ 2 ≤ ((d ^ 2 : ℕ) : ℝ) * (N : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hmain (by linarith : 0 ≤ 1 + δ)
    have h2 : (1 + δ) * ((1 + δ) * ((1 - 8 * δ) * w ^ 200)) + δ / 2 * w ^ 200 ≤
        ((1 - δ) * w ^ 100) ^ 2 := by
      have h3 : (1 + δ) * ((1 + δ) * (1 - 8 * δ)) + δ / 2 ≤ (1 - δ) ^ 2 := by
        have h4 : (1 - δ) ^ 2 - ((1 + δ) * ((1 + δ) * (1 - 8 * δ)) + δ / 2) =
            7 / 2 * δ + 16 * δ ^ 2 + 8 * δ ^ 3 := by ring
        have h5 : 0 ≤ 7 / 2 * δ + 16 * δ ^ 2 + 8 * δ ^ 3 := by positivity
        linarith
      calc
        _ = ((1 + δ) * ((1 + δ) * (1 - 8 * δ)) + δ / 2) * w ^ 200 := by ring
        _ ≤ (1 - δ) ^ 2 * w ^ 200 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by ring
    have h3 : ((1 - δ) * w ^ 100) ^ 2 ≤ ((d : ℝ) * N) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hd 2
    rw [Nat.cast_add, add_mul, Nat.cast_pow d, ← mul_pow]
    linarith
  have := le_of_mul_le_mul_right hsum (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)
  exact_mod_cast this

/-- If `L ≤ n^1.51`, there are at most `4000 n^0.95` new sides. -/
theorem count (hw : w = (L : ℝ) ^ ((1 : ℝ) / 100))
    (hL : (L : ℝ) ≤ (n : ℝ) ^ ((151 : ℝ) / 100)) :
    ((65 * ((L / N + 1) ^ 2 + (n - J * k ^ 2)) : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 100) ≤
      4000 * (n : ℝ) ^ ((95 : ℝ) / 100) := by
  have hL0 : (0 : ℝ) < L := by
    rw [← hP.w_pow]
    exact pow_pos (zero_lt_one.trans_le hP.one_le_w) 100
  have hn1 : (1 : ℝ) ≤ n := by rw [← hP.t_pow]; exact one_le_pow₀ hP.one_le_t
  have hpow (m : ℕ) : w ^ m = (L : ℝ) ^ ((m : ℝ) / 100) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have h1 : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ 2 * (L : ℝ) ^ ((69 : ℝ) / 10000) := by
    calc
      (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (2 * w ^ 69) ^ ((1 : ℝ) / 100) :=
        Real.rpow_le_rpow hP.N_pos.le hP.N_le (by norm_num)
      _ = 2 ^ ((1 : ℝ) / 100) * (w ^ 69) ^ ((1 : ℝ) / 100) :=
        Real.mul_rpow (by norm_num) (pow_nonneg hP.w_nonneg _)
      _ ≤ 2 ^ (1 : ℝ) * (w ^ 69) ^ ((1 : ℝ) / 100) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (pow_nonneg hP.w_nonneg _) _)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 * (L : ℝ) ^ ((69 : ℝ) / 10000) := by
        rw [Real.rpow_one, hpow, ← Real.rpow_mul hL0.le]
        norm_num
  calc
    _ ≤ 2000 * w ^ 62 * (2 * (L : ℝ) ^ ((69 : ℝ) / 10000)) :=
      mul_le_mul hP.cells h1 (by positivity) (by have := hP.w_nonneg; positivity)
    _ = 4000 * (L : ℝ) ^ ((6269 : ℝ) / 10000) := by
      rw [hpow, show (6269 : ℝ) / 10000 = ((62 : ℕ) : ℝ) / 100 + 69 / 10000 by norm_num,
        Real.rpow_add hL0]
      ring
    _ ≤ 4000 * ((n : ℝ) ^ ((151 : ℝ) / 100)) ^ ((6269 : ℝ) / 10000) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL0.le hL (by norm_num)) (by norm_num)
    _ ≤ 4000 * (n : ℝ) ^ ((95 : ℝ) / 100) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

end Params

/-- **Theorem E.** If `L ≤ n^1.51`, at most `4000 n^0.95` squares have sides above `n`. -/
theorem exists_small (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : ℕ,
    (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) / √3 ≤ L →
    ∃ S : Finset ℕ, Icc 1 n ⊆ S ∧ TilesRect L L S ∧
      ((L : ℝ) ≤ (n : ℝ) ^ ((151 : ℝ) / 100) →
        ((#(S \ Icc 1 n) : ℕ) : ℝ) ≤ 4000 * (n : ℝ) ^ ((95 : ℝ) / 100)) := by
  obtain ⟨K₀, H⟩ := exists_board
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧ 1 - 8 * δ = 1 / (1 + ε) ^ 2 := by
    have h1 : 1 / (1 + ε) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have h2 : 0 < 1 / (1 + ε) ^ 2 := by positivity
    exact ⟨(1 - 1 / (1 + ε) ^ 2) / 8, by linarith, by linarith, by ring⟩
  obtain ⟨W, hW⟩ := exists_scales hδ hδ1 K₀
  refine ⟨⌈(max W 0) ^ 10⌉₊, fun n hn L hL => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (n : ℝ) ^ ((1 : ℝ) / 10) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (L : ℝ) ^ ((1 : ℝ) / 100) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have htn : t ^ 10 = n := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hwL : w ^ 100 = L := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have htW : W ≤ t := by
    refine (le_max_left W 0).trans ?_
    refine (pow_le_pow_iff_left₀ (le_max_right _ _) ht0 (by norm_num : 10 ≠ 0)).1 ?_
    rw [htn]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  -- the area condition `n³ / 3 ≤ L² / (1 + ε)²`
  have harea : t ^ 30 / 3 ≤ (1 - 8 * δ) * w ^ 200 := by
    have h1 : 0 ≤ (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) / √3 := by positivity
    have h2 := pow_le_pow_left₀ h1 hL 2
    have h3 : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = t ^ 30 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show t ^ 30 = (t ^ 10) ^ 3 by ring,
        htn, ← Real.rpow_natCast]
      norm_num
    rw [div_pow, mul_pow, h3, Real.sq_sqrt (by norm_num), ← hwL] at h2
    rw [hδε, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      t ^ 30 / 3 * (1 + ε) ^ 2 = (1 + ε) ^ 2 * t ^ 30 / 3 := by ring
      _ ≤ (w ^ 100) ^ 2 := h2
      _ = 1 * w ^ 200 := by ring
  obtain ⟨hS, hKt, hKw⟩ := hW t w htW hw0 harea
  obtain ⟨T, k, N, J, hk, hP⟩ := hS.exists_params htn hwL
  obtain ⟨d, hd, hdN⟩ := hP.exists_free
  have hNpos : 0 < N := by exact_mod_cast hP.N_pos
  have hTpos : 0 < T := by exact_mod_cast hP.T_pos
  have hKT : K₀ ≤ T := by
    have h1 : (K₀ : ℝ) ≤ T :=
      (hKt.trans (le_self_pow₀ hS.one_le_t (by norm_num))).trans hP.T_ge
    exact_mod_cast h1
  have hKN : K₀ ≤ N := by
    have h1 : (K₀ : ℝ) ≤ N :=
      (hKw.trans (le_self_pow₀ hS.one_le_w (by norm_num))).trans hP.N_ge
    exact_mod_cast h1
  have hkT : k ^ 3 ≤ T := by
    have h1 : (k : ℝ) ^ 3 ≤ T := by
      calc
        (k : ℝ) ^ 3 ≤ (t ^ 3) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP.k_le 3
        _ = t ^ 9 := by ring
        _ ≤ T := hP.T_ge
    exact_mod_cast h1
  have hq : 32 * (k * n) + 256 * T ≤ (32 * (k * n) / T + 257) * T := by
    have := Nat.lt_div_mul_add (a := 32 * (k * n)) hTpos
    rw [Nat.add_mul]
    omega
  have hp : L * L ≤ (L / N + 1) ^ 2 * (N * N) := by
    have h1 : L ≤ (L / N + 1) * N := by
      have := Nat.lt_div_mul_add (a := L) hNpos
      rw [Nat.add_mul, one_mul]
      omega
    calc
      L * L ≤ (L / N + 1) * N * ((L / N + 1) * N) := Nat.mul_le_mul h1 h1
      _ = (L / N + 1) ^ 2 * (N * N) := by ring
  have hd0 : 0 < d := by
    have h1 : 0 < (1 - δ) * w ^ 100 :=
      mul_pos (by linarith) (pow_pos (zero_lt_one.trans_le hS.one_le_w) 100)
    exact_mod_cast (mul_pos_iff_of_pos_right hP.N_pos).1 (h1.trans_le hdN)
  obtain ⟨S, h1, h2, h3⟩ := H n T k J N _ d _ _ L hKT hKN hk hkT hP.blocks hq hP.fill_T hP.large
    hP.four_mul_le hP.pow_lt hp hP.fill_N hd0 (Nat.le_add_left 1 _) le_rfl
    (by rw [← hd]; exact Nat.div_mul_le_self _ _) (hP.area_le hdN)
  exact ⟨S, h1, h2, fun hn => h3.trans (hP.count hw hn)⟩

end MoreTilings
