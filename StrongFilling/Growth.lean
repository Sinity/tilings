module

public import StrongFilling.Stage
public import SquareTilings.Plane
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Growth with a logarithmic loss (Theorem 4)

Before stage `j ≥ 1` the boards have side `M 8^j s_j^21`, where `s_j` is the largest power of two up
to `j + 1`. So a board grows by the factor `8` or `8 * 2^21`. Stage `j` uses cells of side
`M 4^j s_j^21` and all sides up to `4^j`. `plane_log` is Theorem 4.
-/

@[expose] public section

namespace StrongFilling

open Finset Real Filter SquareTilings

/-- The largest power of two up to `j + 1`. -/
def pow2 (j : ℕ) : ℕ := 2 ^ Nat.log 2 (j + 1)

lemma pow2_pos (j : ℕ) : 1 ≤ pow2 j := Nat.one_le_two_pow

lemma pow2_le (j : ℕ) : pow2 j ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)

lemma lt_pow2 (j : ℕ) : j + 1 < 2 * pow2 j := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (j + 1)
  rwa [Nat.pow_succ, Nat.mul_comm] at this

lemma pow2_succ (j : ℕ) : pow2 (j + 1) = pow2 j ∨ pow2 (j + 1) = 2 * pow2 j := by
  have h1 : Nat.log 2 (j + 1) ≤ Nat.log 2 (j + 1 + 1) := Nat.log_mono_right (by omega)
  have h2 : Nat.log 2 (j + 1 + 1) ≤ Nat.log 2 (j + 1) + 1 := by
    rw [← Nat.log_mul_base (by norm_num) (by omega)]
    exact Nat.log_mono_right (by omega)
  unfold pow2
  rcases (by omega : Nat.log 2 (j + 1 + 1) = Nat.log 2 (j + 1) ∨
    Nat.log 2 (j + 1 + 1) = Nat.log 2 (j + 1) + 1) with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, Nat.pow_succ, Nat.mul_comm])

/-- Side of the squares that stage `j` adds. -/
def width (M j : ℕ) : ℕ := M * 8 ^ j * pow2 j ^ 21

/-- Side of the cells of stage `j`. -/
def cell (M j : ℕ) : ℕ := M * 4 ^ j * pow2 j ^ 21

/-- Side of the finished boards before stage `j`. -/
def side (M j : ℕ) : ℕ := if j = 0 then 0 else width M j

lemma width_eq (M j : ℕ) : width M j = cell M j * 2 ^ j := by
  unfold width cell
  rw [show 8 ^ j = 4 ^ j * 2 ^ j by rw [← Nat.mul_pow]]
  ring

lemma width_succ (M j : ℕ) : ∃ P, 2 ≤ P ∧ P ≤ 2 ^ 24 ∧ width M (j + 1) = P * width M j := by
  unfold width
  rcases pow2_succ j with h | h
  · exact ⟨8, by norm_num, by norm_num, by rw [h]; ring⟩
  · exact ⟨2 ^ 24, by norm_num, le_rfl, by rw [h]; ring⟩

lemma cell_mono (M j : ℕ) : cell M j ≤ cell M (j + 1) := by
  unfold cell
  have h : pow2 j ≤ pow2 (j + 1) := by have := pow2_succ j; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (Nat.pow_le_pow_left h 21)

lemma log_cell_le {M : ℕ} (hM : 1 ≤ M) (j : ℕ) :
    log (cell M j) ≤ (log M + 25) * pow2 j := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : (1 : ℝ) ≤ pow2 j := by exact_mod_cast pow2_pos j
  have hj : (j : ℝ) + 1 ≤ 2 * pow2 j := by exact_mod_cast (lt_pow2 j).le
  have h4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have h40 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have h1 : log (pow2 j) ≤ pow2 j := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h2 : 0 ≤ log (M : ℝ) := log_natCast_nonneg M
  have h3 : (j : ℝ) * log 4 ≤ 2 * pow2 j * 2 :=
    mul_le_mul (by linarith) h4 h40 (by positivity)
  unfold cell
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    log_pow]
  push_cast
  have h5 : log (M : ℝ) ≤ log M * pow2 j := le_mul_of_one_le_right h2 hs
  linarith

/-- The construction of `r` quarter-planes with its stages. -/
theorem quarter_stages_log (r : ℕ) (hr : 1 ≤ r) :
    ∃ (k : ℕ → Fin r) (x y : ℕ → ℕ) (M : ℕ) (U : ℕ → Finset ℕ), 1 ≤ M ∧
      (∀ c u v, ∃! n, 1 ≤ n ∧ k n = c ∧ Covers (x n) (y n) n u v) ∧
      U 0 = ∅ ∧ (∀ j, U j ⊆ U (j + 1)) ∧
      (∀ j, ∀ n ∈ U j, 1 ≤ n ∧ n ≤ cell M j ∧ x n + n ≤ side M j ∧ y n + n ≤ side M j) ∧
      (∀ j n, 1 ≤ n → n ≤ 4 ^ j → n ∈ U (j + 1)) ∧
      ∀ j c u v, u < side M j → v < side M j →
        ∃ n ∈ U j, k n = c ∧ Covers (x n) (y n) n u v := by
  classical
  obtain ⟨N₀, B, hB, H⟩ := many_squares_log
  obtain ⟨K, hK⟩ : ∃ K, K = r * (2 ^ 24) ^ 2 := ⟨_, rfl⟩
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM1, hM2, hM3⟩ := ((ht.eventually_ge_atTop 25).and
    ((eventually_log_pow (2 * B ^ 2 * K * 2 ^ 21) 21 one_pos).and
      (eventually_ge_atTop (max N₀ 4)))).exists
  rw [rpow_one] at hM2
  obtain ⟨hM0, hM4⟩ := max_le_iff.mp hM3
  have hMpos : 1 ≤ M := by omega
  have hcellM (j : ℕ) : M * 4 ^ j ≤ cell M j :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (pow2_pos j))
  have hcell0 (j : ℕ) : M ≤ cell M j :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans (hcellM j)
  have hlog (j : ℕ) : 1 ≤ log (cell M j : ℝ) := (H _ (hM0.trans (hcell0 j))).1
  have hwidth (j : ℕ) : 0 < width M j := by
    rw [width_eq]
    exact Nat.mul_pos (hMpos.trans (hcell0 j)) (by positivity)
  -- The room in every stage.
  have room (j : ℕ) : 2 * (B * K * 4 ^ j * log (cell M j) ^ 8) ≤
      cell M j / (B * log (cell M j) ^ 13) := by
    have hl := hlog j
    rw [le_div_iff₀ (by positivity)]
    have h1 : log (cell M j : ℝ) ≤ 2 * log M * pow2 j :=
      (log_cell_le hMpos j).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    calc _ = 2 * B ^ 2 * K * 4 ^ j * log (cell M j) ^ 21 := by ring
      _ ≤ 2 * B ^ 2 * K * 4 ^ j * (2 * log M * pow2 j) ^ 21 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1 21) (by positivity)
      _ = 2 * B ^ 2 * K * 2 ^ 21 * log M ^ 21 * (4 ^ j * pow2 j ^ 21) := by ring
      _ ≤ M * (4 ^ j * pow2 j ^ 21) := mul_le_mul_of_nonneg_right hM2 (by positivity)
      _ = _ := by
          unfold cell
          push_cast
          ring
  let I (j : ℕ) (s : State r) : Prop := Good (side M j) s ∧
    (#s.U : ℝ) ≤ B * K * 4 ^ j * log (cell M j) ^ 8 ∧
    (∀ i, i < j → ∀ n, 1 ≤ n → n ≤ 4 ^ i → n ∈ s.U) ∧ ∀ n ∈ s.U, n ≤ cell M j
  have step : ∀ j s, I j s → ∃ s', I (j + 1) s' ∧ Extends s s' := by
    rintro j s ⟨hs, hcard, hall, hside⟩
    obtain ⟨P, hP2, hP, hPw⟩ := width_succ M j
    have hV : side M j = 0 ∨ side M j = width M j := by
      unfold side
      split <;> simp
    have hV1 : side M (j + 1) = P * width M j := by
      rw [← hPw]
      simp [side]
    let F := (Icc 1 (4 ^ j)).filter (· ∉ s.U)
    have hq : (2 ^ j) ^ 2 = 4 ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hFc : #F ≤ (2 ^ j) ^ 2 := by
      rw [hq]
      simpa using card_filter_le (Icc 1 (4 ^ j)) (· ∉ s.U)
    have hbig : 4 * 4 ^ j ≤ cell M j := (Nat.mul_le_mul_right _ hM4).trans (hcellM j)
    have : Nonempty (Blocks r P (side M j)) :=
      ⟨⟨⟨0, hr⟩, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Or.inr (by simp)⟩⟩⟩
    have hκ : (Fintype.card (Blocks r P (side M j)) : ℝ) ≤ K := by
      rw [hK]
      exact_mod_cast (card_blocks r P (side M j)).trans
        (Nat.mul_le_mul_left r (Nat.pow_le_pow_left hP 2))
    have hl := hlog j
    have hcount : B * (Fintype.card (Blocks r P (side M j)) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ 2 *
        log (cell M j) ^ 8 ≤ B * K * 4 ^ j * log (cell M j) ^ 8 := by
      have e : ((2 ^ j : ℕ) : ℝ) ^ 2 = 4 ^ j := by exact_mod_cast hq
      rw [e]
      gcongr
    obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := (H (cell M j) (hM0.trans (hcell0 j))).2 (2 ^ j)
      (width M j) (by rw [width_eq, Nat.mul_div_cancel _ (by positivity)]) Nat.one_le_two_pow
      (by
        have : 2 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
        omega)
      (κ := Blocks r P (side M j)) F s.U hFc
      (fun a ha => by
        have := mem_Icc.mp (mem_filter.mp ha).1
        omega) (by linarith [room j])
    obtain ⟨s', g1, g2, g3⟩ := place (P := P) (W := width M j) hr (by omega) (hwidth j) hV s hs S
      h1 h6 (fun a a' ha => by
        rcases h3 a a' ha with h | h
        · exact (mem_filter.mp h).2
        · exact h.1)
    refine ⟨s', ⟨?_, ?_, ?_, ?_⟩, g2⟩
    · rw [hV1]
      exact g1
    · have c1 : #s'.U ≤ #s.U + ∑ a, #(S a) := by
        rw [g3]
        exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      have c2 : (#s'.U : ℝ) ≤ #s.U + ∑ a, (#(S a) : ℝ) := by exact_mod_cast c1
      have c3 : log (cell M j : ℝ) ≤ log (cell M (j + 1)) :=
        log_le_log (by exact_mod_cast hMpos.trans (hcell0 j)) (by exact_mod_cast cell_mono M j)
      calc (#s'.U : ℝ) ≤ 2 * (B * K * 4 ^ j * log (cell M j) ^ 8) := by linarith
        _ ≤ 2 * (B * K * 4 ^ j * log (cell M (j + 1)) ^ 8) := by gcongr
        _ ≤ 4 * (B * K * 4 ^ j * log (cell M (j + 1)) ^ 8) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring
    · intro i hi n hn hni
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact g2.1 (hall i h n hn hni)
      · rw [g3]
        by_cases hnU : n ∈ s.U
        · exact mem_union_left _ hnU
        · obtain ⟨a, ha⟩ := h2 n (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, hni⟩, hnU⟩)
          exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, ha⟩)
    · intro n hn
      refine le_trans ?_ (cell_mono M j)
      rw [g3] at hn
      rcases mem_union.mp hn with h | h
      · exact hside n h
      · obtain ⟨a, -, ha⟩ := mem_biUnion.mp h
        rcases h3 a n ha with h | h
        · have := mem_Icc.mp (mem_filter.mp h).1
          omega
        · omega
  let s₀ : State r := ⟨∅, fun _ => ⟨0, hr⟩, fun _ => 0, fun _ => 0⟩
  have h₀ : I 0 s₀ := by
    refine ⟨⟨by simp [s₀], fun c u v hu => absurd hu (by simp [side])⟩, ?_, by simp, by simp [s₀]⟩
    have := hlog 0
    simp only [s₀, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨f, hf⟩ := exists_seq I Extends s₀ h₀ step
  have hVj : ∀ j, j ≤ side M j := by
    intro j
    rcases Nat.eq_zero_or_pos j with h | h
    · simp [h]
    · simp only [side, h.ne', ite_false, width_eq]
      exact Nat.lt_two_pow_self.le.trans
        (Nat.le_mul_of_pos_left _ (hMpos.trans (hcell0 j)))
  obtain ⟨k, x, y, hcov, hpos⟩ := limit (side M) hVj f (fun j => (hf j).1.1) (fun j => (hf j).2)
    (fun n hn => ⟨n + 1, (hf (n + 1)).1.2.2.1 n (by omega) n hn
      (Nat.lt_pow_self (by norm_num)).le⟩)
  have hzero : (f 0).U = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro n hn
    have h1 := (hf 0).1.1.1 n hn
    simp only [side, ite_true] at h1
    omega
  refine ⟨k, x, y, M, fun j => (f j).U, hMpos, hcov, hzero, fun j => (hf j).2.1, ?_, ?_, ?_⟩
  · intro j n hn
    obtain ⟨-, e1, e2⟩ := hpos j n hn
    have h1 := (hf j).1.1.1 n hn
    rw [e1, e2]
    exact ⟨h1.1, (hf j).1.2.2.2 n hn, h1.2⟩
  · exact fun j n hn hnj => (hf (j + 1)).1.2.2.1 j (by omega) n hn hnj
  · intro j c u v hu hv
    obtain ⟨n, ⟨hn, hk, hc⟩, -⟩ := (hf j).1.1.2 c u v hu hv
    obtain ⟨e0, e1, e2⟩ := hpos j n hn
    exact ⟨n, hn, e0.trans hk, by rw [e1, e2]; exact hc⟩

/-- Four quarter-planes that meet in a point, with any sequence of boards `b`. -/
theorem four_quarters {k : ℕ → Fin 4} {x y : ℕ → ℕ} {b : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hcov : ∀ c u v, ∃! n, 1 ≤ n ∧ k n = c ∧ Covers (x n) (y n) n u v)
    (hb : ∀ j, ∀ n ∈ U j, x n + n ≤ b j ∧ y n + n ≤ b j)
    (hc : ∀ j c u v, u < b j → v < b j → ∃ n ∈ U j, k n = c ∧ Covers (x n) (y n) n u v) :
    ∃ X Y : ℕ → ℤ, (∀ u v, ∃! n, 1 ≤ n ∧ ZCovers (X n) (Y n) n u v) ∧
      (∀ j, ∀ n ∈ U j, -(b j : ℤ) ≤ X n ∧ X n + n ≤ b j ∧ -(b j : ℤ) ≤ Y n ∧ Y n + n ≤ b j) ∧
      ∀ (j : ℕ) (u v : ℤ), -(b j : ℤ) ≤ u → u < b j → -(b j : ℤ) ≤ v → v < b j →
        ∃ n ∈ U j, ZCovers (X n) (Y n) n u v := by
  let q (u v : ℤ) : Fin 4 := if 0 ≤ u then (if 0 ≤ v then 0 else 3) else (if 0 ≤ v then 1 else 2)
  let a (u : ℤ) : ℕ := if 0 ≤ u then u.toNat else (-u - 1).toNat
  let X (n : ℕ) : ℤ := if k n = 0 ∨ k n = 3 then x n else -(x n : ℤ) - n
  let Y (n : ℕ) : ℤ := if k n = 0 ∨ k n = 1 then y n else -(y n : ℤ) - n
  have key (n : ℕ) (u v : ℤ) :
      ZCovers (X n) (Y n) n u v ↔ k n = q u v ∧ Covers (x n) (y n) n (a u) (a v) := by
    have hk : k n = 0 ∨ k n = 1 ∨ k n = 2 ∨ k n = 3 := by
      generalize k n = b
      fin_cases b <;> simp
    simp only [ZCovers, Covers, X, Y, q, a]
    rcases hk with hk | hk | hk | hk <;> by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;>
      simp [hk, hu, hv] <;> omega
  refine ⟨X, Y, fun u v => ?_, fun j n hn => ?_, fun j u v h1 h2 h3 h4 => ?_⟩
  · simp only [key]
    exact hcov _ _ _
  · have := hb j n hn
    simp only [X, Y]
    split <;> split <;> omega
  · have ha (w : ℤ) (h1 : -(b j : ℤ) ≤ w) (h2 : w < b j) : a w < b j := by
      simp only [a]
      split <;> omega
    obtain ⟨n, hn, hk, hcn⟩ := hc j (q u v) (a u) (a v) (ha u h1 h2) (ha v h3 h4)
    exact ⟨n, hn, (key n u v).2 ⟨hk, hcn⟩⟩

lemma index_le {n j : ℕ} (hn : 1 ≤ n) (h : 4 ^ j ≤ 4 * n) :
    1 / 2 ≤ log (2 * (n : ℝ)) ∧ ((j + 2 : ℕ) : ℝ) ≤ 6 * log (2 * n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : log 2 ≤ log (2 * (n : ℝ)) := log_le_log (by norm_num) (by linarith)
  have h3 := log_two_gt_d9
  have h4 : ((4 : ℝ)) ^ j ≤ 2 * (2 * n) := by
    have : ((4 ^ j : ℕ) : ℝ) ≤ (4 * n : ℕ) := by exact_mod_cast h
    push_cast at this
    linarith
  have h5 := log_le_log (by positivity) h4
  rw [log_pow, log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
    log_pow] at h5
  push_cast at h5 ⊢
  have h6 : (j : ℝ) * (2 * (1 / 2)) ≤ j * (2 * log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)
  constructor <;> linarith

/-- The first stage that uses all sides up to `n`. -/
lemma stage_of_log (n : ℕ) (hn : 1 ≤ n) : ∃ j, n ≤ 4 ^ j ∧ 4 ^ j ≤ 4 * n := by
  have hex : ∃ j, n ≤ 4 ^ j := ⟨n, (Nat.lt_pow_self (by norm_num)).le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]
    omega
  · have h1 := Nat.find_min hex (Nat.sub_one_lt h.ne')
    have h2 : 4 ^ Nat.find hex = 4 * 4 ^ (Nat.find hex - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h]
    omega

/-- Boards that contain `1, …, n` have side `O(n^(3/2) (log 2n)^21)`. -/
lemma side_growth {M n j : ℕ} (hn : 1 ≤ n) (h : 4 ^ j ≤ 4 * n) :
    (side M (j + 1) : ℝ) ≤
      (64 * 6 ^ 21 * M : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 2) * log (2 * n) ^ 21) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl, hj⟩ := index_le hn h
  have h1 : ((pow2 (j + 1) : ℕ) : ℝ) ≤ 6 * log (2 * n) :=
    le_trans (by exact_mod_cast pow2_le (j + 1)) hj
  have h2 : (8 : ℝ) ^ j ≤ 8 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).1 ?_
    rw [mul_pow, ← rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)), ← rpow_mul hn0.le,
      show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    have h3 : ((4 : ℝ) ^ j) ^ 3 ≤ (4 * n) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 3
    have h4 : ((8 : ℝ) ^ j) ^ 2 = ((4 : ℝ) ^ j) ^ 3 := by
      rw [← pow_mul, ← pow_mul, mul_comm j 2, mul_comm j 3, pow_mul, pow_mul]
      norm_num
    rw [h4]
    exact h3.trans_eq (by ring)
  have e : (side M (j + 1) : ℝ) = 8 * M * 8 ^ j * (pow2 (j + 1) : ℝ) ^ 21 := by
    simp only [side, width, Nat.succ_ne_zero, ite_false]
    push_cast
    ring
  rw [e]
  calc _ ≤ 8 * M * (8 * (n : ℝ) ^ ((3 : ℝ) / 2)) * (6 * log (2 * n)) ^ 21 := by gcongr
    _ = _ := by ring

/-- **Theorem 4**, with the bounds `O(n^(3/2) (log 2n)^21)` and `O(s (log 2s)^21)`. -/
theorem plane_log : ∃ x y : ℕ → ℤ,
    (∀ u v, ∃! n, 1 ≤ n ∧ ZCovers (x n) (y n) n u v) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ (a b : ℤ) (W : ℕ),
      (W : ℝ) ≤ C * ((n : ℝ) ^ ((3 : ℝ) / 2) * log (2 * n) ^ 21) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n → a ≤ x i ∧ x i + i ≤ a + W ∧ b ≤ y i ∧ y i + i ≤ b + W) ∧
    ∃ σ : ℕ → ℕ, (∀ i, 1 ≤ σ i) ∧ Function.Injective σ ∧ (∀ n, 1 ≤ n → ∃ i, σ i = n) ∧
      (∀ i, 1 ≤ i → ∃ i' < i, Touch (x (σ i)) (y (σ i)) (σ i) (x (σ i')) (y (σ i')) (σ i')) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i s : ℕ, 1 ≤ s → (∀ i' ≤ i, σ i' ≠ s) →
        ∀ i' ≤ i, (σ i' : ℝ) ≤ C * (s * log (2 * s) ^ 21) := by
  classical
  obtain ⟨k, x', y', M, U, hM, hcov, h0, hU, hb, hall, hc⟩ := quarter_stages_log 4 (by norm_num)
  obtain ⟨x, y, huniq, hb', hc'⟩ := four_quarters hcov (fun j n hn => (hb j n hn).2.2) hc
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨x, y, huniq, ⟨2 * (64 * 6 ^ 21 * M), by positivity, ?_⟩, ?_⟩
  · intro n hn
    obtain ⟨j, h1, h2⟩ := stage_of_log n hn
    have h4 := side_growth (M := M) hn h2
    refine ⟨-(side M (j + 1) : ℤ), -(side M (j + 1) : ℤ), 2 * side M (j + 1), ?_, ?_⟩
    · push_cast
      linarith
    · intro i hi hin
      have := hb' (j + 1) i (hall j i hi (hin.trans h1))
      push_cast
      omega
  · obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_order
      (T := fun n m => Touch (x n) (y n) n (x m) (y m) m) U h0 hU
      (fun n hn => by obtain ⟨j, hj, -⟩ := stage_of_log n hn; exact ⟨j + 1, hall j n hn hj⟩)
      (fun j n hn => (hb j n hn).1) (hall 0 1 le_rfl (by norm_num))
      (fun j A hA hA0 hne => exists_touch huniq (B := side M j)
        (fun n hn => ⟨(hb j n hn).1, hb' j n hn⟩) (hc' j) hA0 hA hne)
    refine ⟨σ, s1, s2, s3, s4, 16 * 6 ^ 21 * M, by positivity, ?_⟩
    intro i s hs hun i' hi'
    obtain ⟨j, hj, hj'⟩ := s5 i
    have hsj : s ∉ U j := by
      intro h
      obtain ⟨l, hl, e⟩ := mem_image.mp (hj h)
      exact hun l (Nat.lt_succ_iff.mp (mem_range.mp hl)) e
    have hle : σ i' ≤ cell M (j + 1) :=
      (hb (j + 1) _ (hj' (mem_image_of_mem _ (mem_range.mpr (by omega))))).2.1
    have hpow : 4 ^ j ≤ 4 * s := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · omega
      · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        have h1 : 4 ^ l ≤ s := by
          by_contra h'
          exact hsj (hall l s hs (by omega))
        rw [pow_succ]
        omega
    obtain ⟨hl, hjs⟩ := index_le hs hpow
    have h1 : ((pow2 (j + 1) : ℕ) : ℝ) ≤ 6 * log (2 * s) :=
      le_trans (by exact_mod_cast pow2_le (j + 1)) hjs
    have h2 : ((4 : ℝ)) ^ (j + 1) ≤ 16 * s := by
      have : ((4 ^ j : ℕ) : ℝ) ≤ (4 * s : ℕ) := by exact_mod_cast hpow
      push_cast at this
      rw [pow_succ]
      linarith
    calc (σ i' : ℝ) ≤ cell M (j + 1) := by exact_mod_cast hle
      _ = M * 4 ^ (j + 1) * (pow2 (j + 1) : ℝ) ^ 21 := by
          unfold cell
          push_cast
          ring
      _ ≤ M * (16 * s) * (6 * log (2 * s)) ^ 21 := by gcongr
      _ = _ := by ring

end StrongFilling
