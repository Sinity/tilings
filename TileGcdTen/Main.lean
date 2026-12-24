module

public import TileGcdTen.Sound
public import TileGcdTen.One10

/-!
# At least ten nonmultiples of every prime greater than three

The nonmultiples of the prime form a level graph, together with the board if the prime does not
divide its side. The search excludes these graphs.
-/

@[expose] public section

namespace TileGcdTen

open Finset TileGcd TileGcd.Level TileGcd.Search

variable {p W H n : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- The search from the first state excludes every level graph, for a prime greater than three. -/
lemma Checked.no_net (pp : p.Prime) (h5 : 5 ≤ p) {bat : Bool} {bt : ℕ × ℕ}
    {A : Finset (ℕ × ℕ)} (N : Net p bat bt A) {K : ℕ} (hK : #A ≤ K) (hA : Short bat bt A)
    (hs : Checked K bat start) {e : ℕ × ℕ} (he : e ∈ A) (hb : bat = true → e = bt) : False := by
  have : Fact p.Prime := ⟨pp⟩
  have c0 : cl [0, 1] 0 = 0 := rfl
  have c1 : cl [0, 1] 1 = 1 := rfl
  have hi : img (fun i ↦ if i = 0 then e.1 else e.2) (0, 1) = e := pr_of_lt (N.lt e he)
  have hlt := N.lt e he
  have hr := N.res e he
  refine hs.sound (by omega) N hK hA (fun i ↦ if i = 0 then e.1 else e.2)
    (fun i ↦ if i = 0 then (e.1 : ZMod p) else e.2)
    ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, by simp [start], ?_, ?_⟩,
      ⟨Or.inl rfl, ?_, fun q hq ↦ by simp [start] at hq⟩, by simp [start], ?_, ?_, ?_⟩ <;>
    simp only [start, List.length_cons, List.length_nil, List.mem_singleton, forall_eq, hi]
  · intro i hi j hj h
    split_ifs at h <;> omega
  · intro i hi
    interval_cases i <;> simp [c0, c1]
  · intro i hi
    interval_cases i <;> simp [c0, c1]
  · intro a ha b hb h
    interval_cases a <;> interval_cases b <;> simp_all
  · intro a ha
    exact ⟨a, ha, by interval_cases a <;> rfl⟩
  · simp
  · exact he
  · cases bat with
    | false => rfl
    | true => rw [hb rfl]; simp [Search.wt, om]
  · intro i hi
    exact ⟨(0, 1), rfl, by simp only; omega⟩
  · exact fun hh ↦ ⟨trivial, hb hh⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · simp
  · intro i _ hi
    omega
  · intro _ j _ hj hA
    interval_cases j
    · exact absurd hA (N.not_self _)
    · simp

/-- If a prime greater than three divides both sides of a squared rectangle and the sides of the
squares have no common divisor, then at least ten sides are not divisible by the prime. -/
theorem ten_nonmult_of_dvd (h : Rect W H S x y) (hg : S.gcd id = 1) (pp : p.Prime) (h5 : 5 ≤ p)
    (hW : p ∣ W) (hH : p ∣ H) : 10 ≤ #(nonmult p S) := by
  by_contra hlt
  rw [← edges_card p S y] at hlt
  obtain ⟨e, he⟩ : (edges p S y).Nonempty := (nonmult_nonempty hg pp.two_le).image _
  exact Zero.all.no_net pp h5 (net_zero h hW hH) (by omega) (fun hh ↦ by simp at hh) he
    (fun hh ↦ by simp at hh)

/-- At most nine different numbers whose squares have at most the sum `n ^ 2` have a sum less than
`3 * n`. -/
lemma sum_lt (hn : 0 < n) (hc : #S ≤ 9) (h : ∑ i ∈ S, i ^ 2 ≤ n ^ 2) :
    ∑ i ∈ S, (i : ℤ) < 3 * n := by
  by_contra hlt
  have h' : ∑ i ∈ S, (i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by exact_mod_cast h
  have hc' : (#S : ℤ) ≤ 9 := by exact_mod_cast hc
  have e : ∑ i ∈ S, (3 * (i : ℤ) - n) ^ 2 =
      9 * ∑ i ∈ S, (i : ℤ) ^ 2 - 6 * n * ∑ i ∈ S, (i : ℤ) + #S * (n : ℤ) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h0 : ∑ i ∈ S, (3 * (i : ℤ) - n) ^ 2 ≤ 0 := by
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg (n : ℤ))]
  have hz : ∀ i ∈ S, (3 * (i : ℤ) - n) ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp
      (h0.antisymm (sum_nonneg fun i _ ↦ sq_nonneg _))
  have h3 : ∀ i ∈ S, 3 * i = n := fun i hi ↦ by
    have := pow_eq_zero_iff two_ne_zero |>.mp (hz i hi)
    omega
  have h1 : #S ≤ 1 := card_le_one.mpr fun i hi j hj ↦ by
    have := h3 i hi
    have := h3 j hj
    omega
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp at hlt
    omega
  · rw [← eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simpa using h1),
      sum_singleton] at hlt
    have := h3 i hi
    omega

/-- If a prime greater than three does not divide the side of a squared square, then at least ten
sides are not divisible by the prime. -/
theorem ten_nonmult_of_not_dvd (h : Rect n n S x y) (pp : p.Prime) (h5 : 5 ≤ p)
    (hn : ¬ p ∣ n) : 10 ≤ #(nonmult p S) := by
  by_contra hlt
  have hside : ∀ i ∈ S, i < n := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := exists_mem_ne (by have := h.nontrivial; omega : 1 < #S) i
    have fi := h.fits i hi
    have fj := h.fits j hj
    have := h.apart i hi j hj (Ne.symm hji)
    omega
  obtain ⟨hnot, N⟩ := net_one h hn hside
  have hsum : ∑ i ∈ nonmult p S, i ^ 2 ≤ n ^ 2 := by
    rw [sq n, ← h.area]
    exact sum_le_sum_of_subset (filter_subset _ _)
  refine One.all.no_net pp h5 N ?_ (fun _ ↦ ?_) (mem_insert_self _ _) (fun _ ↦ rfl)
  · rw [card_insert_of_notMem hnot, edges_card]
    omega
  · rw [erase_insert hnot, edges, sum_image (fun i _ j _ e ↦ edge_inj y e)]
    simpa [edge] using sum_lt h.posW (by omega) hsum

end TileGcdTen

namespace TileGcd
open Finset

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- If a prime `p ≥ 5` divides both sides of a primitive perfect squared rectangle, at least ten
sides are not divisible by `p`. -/
theorem ten_nonmult_rect {p : ℕ} (h : Rect W H S x y) (hg : S.gcd id = 1) (pp : p.Prime)
    (h5 : 5 ≤ p) (hW : p ∣ W) (hH : p ∣ H) : 10 ≤ (nonmult p S).card :=
  TileGcdTen.ten_nonmult_of_dvd h hg pp h5 hW hH

/-- In a primitive perfect squared square, at least ten sides are not divisible by a prime
`p ≥ 5`. -/
theorem ten_nonmult {n p : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) (pp : p.Prime)
    (h5 : 5 ≤ p) : 10 ≤ (nonmult p S).card := by
  by_cases hn : p ∣ n
  · exact ten_nonmult_rect h hg pp h5 hn hn
  · exact TileGcdTen.ten_nonmult_of_not_dvd h pp h5 hn

end TileGcd
