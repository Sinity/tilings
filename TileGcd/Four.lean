module

public import TileGcd.Nine

@[expose] public section

/-!
# Eight deletions at most double the gcd

Give every odd side the sign that makes it `1` modulo `4`. By the class law modulo `4` the odd
tiles fall into four groups with the same signed sum. If there are exactly eight of them and all
other sides are multiples of four, the area modulo `16` makes this sum odd, so two of the groups
consist of a single tile each, and these two tiles have the same side. Hence a primitive square has
at least nine sides that are not multiples of four, and a primitive rectangle whose two sides are
multiples of four has at least ten.
-/

namespace TileGcd
open Finset

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- The side `i` with the sign that makes it `1` modulo `4`, for odd `i`. -/
def sgn (i : ℕ) : ℤ := if i % 4 = 1 then i else -i

/-- The two ends of an odd tile lie in the classes `r` and `r + 1` modulo `4`; this is `r`. -/
def grp (y : ℕ → ℕ) (i : ℕ) : ℕ := if i % 4 = 1 then y i % 4 else (y i + i) % 4

/-- The odd sides in group `r`. -/
def part (S : Finset ℕ) (y : ℕ → ℕ) (r : ℕ) : Finset ℕ := {i ∈ S | i % 2 = 1 ∧ grp y i = r}

lemma term (i b r : ℕ) (hi : i % 2 = 1 ∨ i % 4 = 0) (hr : r < 4) :
    (i : ℤ) * ((if (b + i) % 4 = (r + 1) % 4 then 1 else 0) - (if b % 4 = (r + 1) % 4 then 1 else 0))
      = (if i % 2 = 1 ∧ (if i % 4 = 1 then b % 4 else (b + i) % 4) = r then sgn i else 0)
        - (if i % 2 = 1 ∧ (if i % 4 = 1 then b % 4 else (b + i) % 4) = (r + 1) % 4
            then sgn i else 0) := by
  unfold sgn
  split_ifs <;> omega

/-- Neighbouring groups have the same signed sum. -/
lemma sum_part (h : Rect W H S x y) (hH : 4 ∣ H) (hS : ∀ i ∈ S, i % 2 = 1 ∨ i % 4 = 0) {r : ℕ}
    (hr : r < 4) : ∑ i ∈ part S y r, sgn i = ∑ i ∈ part S y ((r + 1) % 4), sgn i := by
  have e := potential h (fun t : ℕ => if t % 4 = (r + 1) % 4 then (1 : ℤ) else 0)
  have hH' : H % 4 = 0 % 4 := by omega
  simp only [hH', sub_self, mul_zero] at e
  rw [sum_congr rfl fun i hi => term i (y i) r (hS i hi) hr, sum_sub_distrib] at e
  rw [← sum_filter, ← sum_filter] at e
  exact sub_eq_zero.mp e

lemma sum_mod (r : ℕ) : (4 : ℤ) ∣ ∑ i ∈ part S y r, sgn i - #(part S y r) := by
  rw [card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
  refine dvd_sum fun i hi => ?_
  have := (mem_filter.mp hi).2.1
  unfold sgn
  split_ifs <;> push_cast <;> omega

/-- A sum over the odd sides, group by group. -/
lemma sum_groups (f : ℕ → ℤ) : ∑ i ∈ S with i % 2 = 1, f i = ∑ i ∈ part S y 0, f i +
    ∑ i ∈ part S y 1, f i + ∑ i ∈ part S y 2, f i + ∑ i ∈ part S y 3, f i := by
  simp only [part, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have : grp y i < 4 := by unfold grp; split_ifs <;> omega
  by_cases ho : i % 2 = 1
  · obtain g | g | g | g : grp y i = 0 ∨ grp y i = 1 ∨ grp y i = 2 ∨ grp y i = 3 := by omega
    all_goals simp [ho, g]
  · simp [ho]

lemma sq_mod (i : ℕ) (hi : i % 2 = 1 ∨ i % 4 = 0) :
    (16 : ℤ) ∣ (i : ℤ) ^ 2 - (if i % 2 = 1 then 2 * sgn i - 1 else 0) := by
  unfold sgn
  obtain ⟨q, hq⟩ : ∃ q, q = i / 4 := ⟨_, rfl⟩
  obtain e | e | e : i = 4 * q ∨ i = 4 * q + 1 ∨ i = 4 * q + 3 := by omega
  · exact ⟨(q : ℤ) ^ 2, by rw [ite_eq_right (by omega), e]; push_cast; ring⟩
  · refine ⟨(q : ℤ) ^ 2, ?_⟩
    rw [ite_eq_left (by omega), ite_eq_left (by omega), e]; push_cast; ring
  · refine ⟨((q : ℤ) + 1) ^ 2, ?_⟩
    rw [ite_eq_left (by omega), ite_eq_right (by omega), e]; push_cast; ring

/-- Two groups with a single tile each and equal signed sums cannot exist. -/
lemma not_single {r r' : ℕ} (hne : r ≠ r') (h1 : #(part S y r) = 1) (h2 : #(part S y r') = 1)
    (e : ∑ i ∈ part S y r, sgn i = ∑ i ∈ part S y r', sgn i) : False := by
  obtain ⟨i, hi⟩ := card_eq_one.mp h1
  obtain ⟨j, hj⟩ := card_eq_one.mp h2
  have mi := (mem_filter.mp (hi ▸ mem_singleton_self i : i ∈ part S y r)).2
  have mj := (mem_filter.mp (hj ▸ mem_singleton_self j : j ∈ part S y r')).2
  rw [hi, hj, sum_singleton, sum_singleton] at e
  have : i = j := by
    unfold sgn at e
    split_ifs at e <;> omega
  subst this
  exact hne (mi.2.symm.trans mj.2)

/-- If all sides that are not multiples of four are odd, their number is not eight. -/
lemma not_eight (h : Rect W H S x y) (hW : 4 ∣ W) (hH : 4 ∣ H)
    (hS : ∀ i ∈ S, i % 2 = 1 ∨ i % 4 = 0) (h8 : #{i ∈ S | i % 2 = 1} = 8) : False := by
  have e0 := sum_part h hH hS (r := 0) (by omega)
  have e1 := sum_part h hH hS (r := 1) (by omega)
  have e2 := sum_part h hH hS (r := 2) (by omega)
  norm_num at e0 e1 e2
  have m0 := sum_mod (S := S) (y := y) 0
  have m1 := sum_mod (S := S) (y := y) 1
  have m2 := sum_mod (S := S) (y := y) 2
  have m3 := sum_mod (S := S) (y := y) 3
  have c := sum_groups (S := S) (y := y) fun _ => 1
  have s := sum_groups (S := S) (y := y) sgn
  simp only [sum_const, nsmul_eq_mul, mul_one, h8] at c
  have a : (16 : ℤ) ∣ (W * H : ℕ) - (2 * ∑ i ∈ S with i % 2 = 1, sgn i - 8) := by
    have d := dvd_sum fun i hi => sq_mod i (hS i hi)
    rw [sum_sub_distrib, ← sum_filter, sum_sub_distrib, ← mul_sum] at d
    simp only [sum_const, nsmul_eq_mul, mul_one, h8] at d
    rw [← h.area]
    push_cast at d ⊢
    exact d
  have wh : 16 ∣ W * H := mul_dvd_mul hW hH
  have n01 := not_single (S := S) (y := y) (r := 0) (r' := 1) (by decide)
  have n02 := not_single (S := S) (y := y) (r := 0) (r' := 2) (by decide)
  have n03 := not_single (S := S) (y := y) (r := 0) (r' := 3) (by decide)
  have n12 := not_single (S := S) (y := y) (r := 1) (r' := 2) (by decide)
  have n13 := not_single (S := S) (y := y) (r := 1) (r' := 3) (by decide)
  have n23 := not_single (S := S) (y := y) (r := 2) (r' := 3) (by decide)
  rw [s] at a
  generalize ∑ i ∈ part S y 0, sgn i = a0 at *
  generalize ∑ i ∈ part S y 1, sgn i = a1 at *
  generalize ∑ i ∈ part S y 2, sgn i = a2 at *
  generalize ∑ i ∈ part S y 3, sgn i = a3 at *
  generalize #(part S y 0) = k0 at *
  generalize #(part S y 1) = k1 at *
  generalize #(part S y 2) = k2 at *
  generalize #(part S y 3) = k3 at *
  generalize W * H = A at *
  subst e0 e1 e2
  replace n01 : ¬ (k0 = 1 ∧ k1 = 1) := fun u => n01 u.1 u.2 rfl
  replace n02 : ¬ (k0 = 1 ∧ k2 = 1) := fun u => n02 u.1 u.2 rfl
  replace n03 : ¬ (k0 = 1 ∧ k3 = 1) := fun u => n03 u.1 u.2 rfl
  replace n12 : ¬ (k1 = 1 ∧ k2 = 1) := fun u => n12 u.1 u.2 rfl
  replace n13 : ¬ (k1 = 1 ∧ k3 = 1) := fun u => n13 u.1 u.2 rfl
  replace n23 : ¬ (k2 = 1 ∧ k3 = 1) := fun u => n23 u.1 u.2 rfl
  push_cast at c
  omega

/-- The area modulo eight counts the odd sides and the sides that are twice an odd number. -/
lemma area_mod_eight (h : Rect W H S x y) :
    (8 : ℤ) ∣ (W * H : ℕ) - (#{i ∈ S | i % 2 = 1} + 4 * #{i ∈ S | i % 4 = 2}) := by
  rw [← h.area, card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter]
  push_cast
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  obtain ⟨q, hq⟩ : ∃ q, q = i / 4 := ⟨_, rfl⟩
  obtain e | e | e | e : i = 4 * q ∨ i = 4 * q + 1 ∨ i = 4 * q + 2 ∨ i = 4 * q + 3 := by omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), e]
    exact ⟨2 * (q : ℤ) ^ 2, by push_cast; ring⟩
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), e]
    exact ⟨2 * (q : ℤ) ^ 2 + q, by push_cast; ring⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), e]
    exact ⟨2 * (q : ℤ) ^ 2 + 2 * q, by push_cast; ring⟩
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), e]
    exact ⟨2 * (q : ℤ) ^ 2 + 3 * q + 1, by push_cast; ring⟩

lemma card_split (S : Finset ℕ) :
    #(nonmult 4 S) = #{i ∈ S | i % 2 = 1} + #{i ∈ S | i % 4 = 2} := by
  rw [nonmult, ← card_union_of_disjoint (disjoint_filter.mpr fun i _ _ => by omega), ← filter_or]
  exact congrArg card (filter_congr fun i _ => by omega)

/-- If four divides both sides of a rectangle that is tiled by squares with distinct sides without
a common divisor, then at least ten sides of squares are not multiples of four. -/
theorem ten_nonmult_four (h : Rect W H S x y) (hg : S.gcd id = 1) (hW : 4 ∣ W) (hH : 4 ∣ H) :
    10 ≤ (nonmult 4 S).card := by
  have two : 2 ∣ 4 := by decide
  have h6 : 6 ≤ #{i ∈ S | ¬ 2 ∣ i} :=
    six_nonmult h hg le_rfl (two.trans hW) (two.trans hH)
  have eo : {i ∈ S | ¬ 2 ∣ i} = {i ∈ S | i % 2 = 1} := filter_congr fun i _ => by omega
  rw [eo] at h6
  have ar := area_mod_eight h
  have wh : 16 ∣ W * H := mul_dvd_mul hW hH
  rw [card_split]
  by_contra hc
  have h8 : #{i ∈ S | i % 2 = 1} = 8 := by omega
  have h0 : #{i ∈ S | i % 4 = 2} = 0 := by omega
  refine not_eight h hW hH (fun i hi => ?_) h8
  have : ¬ i % 4 = 2 := filter_eq_empty_iff.mp (card_eq_zero.mp h0) hi
  omega

/-- In a square that is tiled by squares with distinct sides without a common divisor, at least
nine sides of squares are not multiples of four. -/
theorem nine_nonmult_four {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) :
    9 ≤ (nonmult 4 S).card := by
  by_cases h4 : 4 ∣ n
  · have := ten_nonmult_four h hg h4 h4
    omega
  have lb : 8 + n % 2 ≤ #{i ∈ S | i % 2 = 1} := SquareParity.lowerBound h.toTiling hg
  have ar := area_mod_eight h
  rw [card_split]
  by_contra hc
  obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
  have : n * n = 8 * (2 * q * q + 2 * q) + 4 := by rw [hq]; ring
  omega

/-- **Eight deletions.** Deleting at most eight tiles from a square that is tiled by at least two
squares with distinct sides leaves the gcd of the sides unchanged or doubles it. -/
theorem delete_eight_double {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 8) :
    (S \ D).gcd id = S.gcd id ∨ (S \ D).gcd id = 2 * S.gcd id := by
  have odd {p : ℕ} (pp : p.Prime) (hp : p ≠ 2) := delete_eight h hc pp hp
  have gpos := gcd_pos h
  have four : ¬ 4 * S.gcd id ∣ (S \ D).gcd id := by
    obtain ⟨W', H', S', D', x', y', h', hg', hW, hH, -, hD', e, -⟩ := transfer h D
    have hWH : W' = H' := Nat.eq_of_mul_eq_mul_left gpos (hW.symm.trans hH)
    subst hWH
    intro hdvd
    rw [e, mul_comm 4] at hdvd
    have hp : 4 ∣ (S' \ D').gcd id := (Nat.mul_dvd_mul_iff_left gpos).mp hdvd
    have h9 := nine_nonmult_four h' hg'
    have sub : nonmult 4 S' ⊆ D' := by
      intro i hi
      obtain ⟨hiS, hni⟩ := mem_filter.mp hi
      by_contra hiD
      exact hni (hp.trans (Finset.gcd_dvd (f := id) (mem_sdiff.mpr ⟨hiS, hiD⟩)))
    have := card_le_card sub
    omega
  obtain ⟨q, hq⟩ : S.gcd id ∣ (S \ D).gcd id := Finset.gcd_mono sdiff_subset
  have no {k : ℕ} (hk : k ∣ q) : k * S.gcd id ∣ (S \ D).gcd id := by
    rw [hq, mul_comm k]
    exact Nat.mul_dvd_mul_left _ hk
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd q with ⟨k, rfl⟩ | ⟨p, pp, hp, ho⟩
  · obtain rfl | rfl | hk : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    · left; rw [hq]; ring
    · right; rw [hq]; ring
    · exact absurd (no (pow_dvd_pow 2 hk)) four
  · exact absurd (no hp) (odd pp (by rintro rfl; exact absurd ho (by decide)))

end TileGcd
