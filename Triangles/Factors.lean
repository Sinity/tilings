module

public import Triangles.Rhombus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# The factors of the rhombi

The set `factors` consists of the numbers prime to `30030 = 2 * 3 * 5 * 7 * 11 * 13` in the
intervals `[start j, width * start j]`, where `start` grows very fast. At the end of an interval,
the products of factors with `32`, `33` and `65` have density more than `1 / 69`. Just before the
next interval, all products of factors with sides of the rhombus are rare.
-/

@[expose] public section

namespace Triangles
open Finset

/-- The quotient of the ends of an interval. -/
def width : ℕ := 33 * 65 * 30030

/-- The left ends of the intervals. -/
def start : ℕ → ℕ
  | 0 => 1
  | j + 1 => (width * start j) ^ 2 + 1

/-- The numbers prime to `30030` in the intervals. -/
def factors : Set ℕ := {c | Nat.Coprime 30030 c ∧ ∃ j, start j ≤ c ∧ c ≤ width * start j}

theorem start_lt_succ (j : ℕ) : start j < start (j + 1) := by
  have h : 1 ≤ width := by norm_num [width]
  calc start j ≤ width * start j := Nat.le_mul_of_pos_left _ h
    _ ≤ (width * start j) ^ 2 := Nat.le_self_pow two_ne_zero _
    _ < start (j + 1) := Nat.lt_succ_self _

theorem start_mono : StrictMono start := strictMono_nat_of_lt_succ start_lt_succ

theorem start_pos (j : ℕ) : 0 < start j :=
  Nat.lt_of_lt_of_le Nat.one_pos (start_mono.monotone (Nat.zero_le j) : start 0 ≤ start j)

theorem factors_pos {c : ℕ} (hc : c ∈ factors) : 0 < c := by
  obtain ⟨-, j, hj, -⟩ := hc
  exact (start_pos j).trans_le hj

/-- The factors before an interval lie in the intervals before it. -/
theorem factors_le {c j : ℕ} (hc : c ∈ factors) (h : c < start (j + 1)) : c ≤ width * start j := by
  obtain ⟨-, i, hi, hi'⟩ := hc
  have : i < j + 1 := start_mono.lt_iff_lt.1 (hi.trans_lt h)
  exact hi'.trans (Nat.mul_le_mul_left _ (start_mono.monotone (Nat.le_of_lt_succ this)))

/-- A product of a factor and a side of the rhombus determines the side. -/
theorem side_eq : ∀ c ∈ factors, ∀ c' ∈ factors, ∀ a ∈ sides, ∀ a' ∈ sides,
    c * a = c' * a' → a = a' := by
  have dvd : ∀ a ∈ sides, a ∣ 30030 ^ 6 := by decide +kernel
  have key : ∀ c ∈ factors, ∀ c' ∈ factors, ∀ a ∈ sides, ∀ a' ∈ sides,
      c * a = c' * a' → a ∣ a' := by
    intro c _ c' hc' a ha a' _ h
    have cop : Nat.Coprime a c' := (Nat.Coprime.pow_left 6 hc'.1).coprime_dvd_left (dvd a ha)
    exact cop.dvd_of_dvd_mul_left (h ▸ Dvd.intro_left c rfl)
  exact fun c hc c' hc' a ha a' ha' h =>
    Nat.dvd_antisymm (key c hc c' hc' a ha a' ha' h) (key c' hc' c hc a' ha' a ha h.symm)

/-- The products that are missing in the tiling by squares. -/
def missing : Set ℕ := {n | ∃ c ∈ factors, ∃ a ∈ sides, a ≠ 65 ∧ n = c * a}

open scoped Classical in
/-- Just before an interval, the missing products are rare. -/
theorem missing_rare (N₁ : ℕ) : ∃ N ≥ N₁,
    (#{n ∈ Icc 1 N | n ∈ missing} : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) / 2 := by
  set M := width * start N₁ with hM
  have start_le : N₁ ≤ start N₁ := start_mono.id_le N₁
  have M_large : 484 ≤ M := le_trans (by norm_num [width])
    (Nat.le_mul_of_pos_right width (start_pos N₁))
  have M_ge : start N₁ ≤ M := Nat.le_mul_of_pos_left _ (by norm_num [width])
  refine ⟨M ^ 2, (start_le.trans M_ge).trans (Nat.le_self_pow two_ne_zero M), ?_⟩
  have sub : {n ∈ Icc 1 (M ^ 2) | n ∈ missing} ⊆
      (Icc 1 M ×ˢ sides.erase 65).image fun s => s.1 * s.2 := by
    intro n hn
    obtain ⟨hn, c, hc, a, ha, h65, rfl⟩ := mem_filter.1 hn
    have a1 := (corner_le a ha).1
    have : c < start (N₁ + 1) := Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right c a1).trans
      (mem_Icc.1 hn).2)
    exact mem_image.2 ⟨(c, a), mem_product.2 ⟨mem_Icc.2 ⟨factors_pos hc, factors_le hc this⟩,
      mem_erase.2 ⟨h65, ha⟩⟩, rfl⟩
  have count : #{n ∈ Icc 1 (M ^ 2) | n ∈ missing} ≤ M * 11 := by
    refine (card_le_card sub).trans (card_image_le.trans (le_of_eq ?_))
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    rfl
  have M_large' : (484 : ℝ) ≤ M := by exact_mod_cast M_large
  have root : (22 : ℝ) ≤ (M : ℝ) ^ ((94 : ℝ) / 100) := by
    calc (22 : ℝ) = √484 := by
          rw [show (484 : ℝ) = 22 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ √M := Real.sqrt_le_sqrt M_large'
      _ = (M : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have power : ((M ^ 2 : ℕ) : ℝ) ^ ((97 : ℝ) / 100) = M * (M : ℝ) ^ ((94 : ℝ) / 100) := by
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_one_add' (by positivity)
      (by norm_num)]
    norm_num
  rw [power]
  have : (#{n ∈ Icc 1 (M ^ 2) | n ∈ missing} : ℝ) ≤ M * 11 := by exact_mod_cast count
  nlinarith

/-- The numbers prime to `30030` in a multiple of the period. -/
theorem card_coprime (m : ℕ) : #{c ∈ range (30030 * m) | Nat.Coprime 30030 c} = 5760 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := Nat.filter_coprime_Ico_eq_totient 30030 (30030 * m)
    have t : Nat.totient 30030 = 5760 := by
      rw [show 30030 = 2 * 3 * 5 * 7 * 11 * 13 by norm_num]
      repeat rw [Nat.totient_mul (by norm_num)]
      repeat rw [Nat.totient_prime (by norm_num)]
    rw [t] at h
    rw [mul_add, mul_one, mul_add, mul_one, ← ih, ← h, range_eq_Ico, range_eq_Ico,
      ← card_union_of_disjoint, ← filter_union, Ico_union_Ico_eq_Ico (Nat.zero_le _)
      (Nat.le_add_right _ _)]
    exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)

open scoped Classical in
/-- At the end of an interval, the products with `32`, `33` and `65` are frequent. -/
theorem once_frequent (N₀ : ℕ) : ∃ N ≥ N₀,
    N ≤ 69 * #{n ∈ Icc 1 N | ∃ c ∈ factors, n = c * 32 ∨ n = c * 33 ∨ n = c * 65} := by
  set y := start N₀ with hy
  have y_pos : 0 < y := start_pos N₀
  have y_ge : N₀ ≤ y := start_mono.id_le N₀
  refine ⟨32 * (width * y), by simp only [width]; omega, ?_⟩
  -- the factors in the interval, up to `30030 m`
  let F : ℕ → Finset ℕ := fun m => {c ∈ range (30030 * m) | Nat.Coprime 30030 c} \ range y
  have card_F : ∀ m, 5760 * m ≤ #(F m) + y := by
    intro m
    have := le_card_sdiff (range y) {c ∈ range (30030 * m) | Nat.Coprime 30030 c}
    rw [card_coprime, card_range] at this
    simp only [F]
    omega
  have mem_F : ∀ {m c}, m ≤ 33 * 65 * y → c ∈ F m → c ∈ factors ∧ 0 < c ∧ c < 30030 * m := by
    intro m c hm hc
    obtain ⟨hc, hc'⟩ := mem_sdiff.1 hc
    obtain ⟨hc, cop⟩ := mem_filter.1 hc
    rw [mem_range] at hc hc'
    have : c ∈ factors := ⟨cop, N₀, by omega, by simp only [width]; omega⟩
    exact ⟨this, factors_pos this, hc⟩
  have card_image : ∀ m a, 0 < a → #((F m).image (· * a)) = #(F m) := fun m a ha =>
    card_image_of_injective _ fun c c' h => Nat.eq_of_mul_eq_mul_right ha h
  have disj : ∀ m m' a a', m ≤ 33 * 65 * y → m' ≤ 33 * 65 * y → a ∈ sides → a' ∈ sides → a ≠ a' →
      Disjoint ((F m).image (· * a)) ((F m').image (· * a')) := by
    intro m m' a a' hm hm' ha ha' ne
    refine disjoint_left.2 fun n h h' => ne ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.1 h
    obtain ⟨c', hc', e⟩ := mem_image.1 h'
    exact side_eq c (mem_F hm hc).1 c' (mem_F hm' hc').1 a ha a' ha' e.symm
  have sub : (F (33 * 65 * y)).image (· * 32) ∪ ((F (32 * 65 * y)).image (· * 33) ∪
      (F (32 * 33 * y)).image (· * 65)) ⊆ {n ∈ Icc 1 (32 * (width * y)) |
        ∃ c ∈ factors, n = c * 32 ∨ n = c * 33 ∨ n = c * 65} := by
    refine union_subset ?_ (union_subset ?_ ?_)
    all_goals
      intro n hn
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hn
      obtain ⟨h₁, h₂, h₃⟩ := mem_F (by omega) hc
      refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by simp only [width]; omega⟩, c, h₁, ?_⟩
      simp
  have total := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_right.2 ⟨disj _ _ _ _ (by omega) (by omega) (by decide)
    (by decide) (by norm_num), disj _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by norm_num)⟩), card_union_of_disjoint (disj _ _ _ _ (by omega) (by omega) (by decide)
    (by decide) (by norm_num)), card_image _ _ (by norm_num), card_image _ _ (by norm_num),
    card_image _ _ (by norm_num)] at total
  have h₁ := card_F (33 * 65 * y)
  have h₂ := card_F (32 * 65 * y)
  have h₃ := card_F (32 * 33 * y)
  simp only [width] at total ⊢
  omega

end Triangles
