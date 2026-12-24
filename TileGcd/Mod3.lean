module

public import TileGcd.Deletion
public import TileGcd.Six

@[expose] public section

/-!
# The modulus three, and deletions when a prime divides the reduced board

Squares of nonmultiples of three are one modulo three, so the number of sides
not divisible by three is congruent to the board area (`card_mod_three`).
Together with the general bounds this gives residue dependent minima.
-/

namespace TileGcd
open Finset SquareParity

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

private lemma sq_mod_three (n : ℕ) : n ^ 2 % 3 = if 3 ∣ n then 0 else 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [sq, Nat.mul_mod]
  rcases h with h | h | h <;> rw [h] <;> split_ifs <;> omega

/-- Modulo three, the total area counts the sides not divisible by three. -/
theorem area_mod_three (S : Finset ℕ) :
    (∑ i ∈ S, i ^ 2) % 3 = (nonmult 3 S).card % 3 := by
  unfold nonmult
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, Nat.add_mod, ih, sq_mod_three, filter_insert]
    by_cases hd : 3 ∣ i
    · simp only [hd, ite_true, not_true_eq_false, ite_false]
      omega
    · simp only [hd, ite_false, not_false_eq_true, ite_true]
      rw [card_insert_of_notMem (by simp [hi])]
      omega

/-- The number of sides not divisible by three is the board area modulo three. -/
theorem card_mod_three (h : Rect W H S x y) : (nonmult 3 S).card % 3 = W * H % 3 := by
  rw [← area_mod_three, h.area]

/-- A primitive perfect squared rectangle of area two modulo three has at
least five sides not divisible by three. `Witness.witness_three` attains it. -/
theorem five_nonmult_three (h : Rect W H S x y) (hg : S.gcd id = 1)
    (hWH : W * H % 3 = 2) : 5 ≤ (nonmult 3 S).card := by
  have h3 := three_nonmult h hg (m := 3) (by norm_num)
  have hc := card_mod_three h
  omega

/-- A primitive perfect squared square of side prime to three has at least four
sides not divisible by three, and their number is one modulo three. -/
theorem four_nonmult_three {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1)
    (hn : ¬ 3 ∣ n) : 4 ≤ (nonmult 3 S).card ∧ (nonmult 3 S).card % 3 = 1 := by
  have h3 := three_nonmult h hg (m := 3) (by norm_num)
  have hc := card_mod_three h
  have hsq : n * n % 3 = 1 := by
    have h' : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rw [Nat.mul_mod]
    rcases h' with h' | h' <;> rw [h']
  omega

/-- If seven-deletion invariance holds in the form `EightNonmultiples`, the
modulus three needs nine nonmultiples when three divides the side and ten
otherwise. -/
theorem nine_ten_of (hyp : EightNonmultiples) {n : ℕ} (h : Rect n n S x y)
    (hg : S.gcd id = 1) : 9 + (if 3 ∣ n then 0 else 1) ≤ (nonmult 3 S).card := by
  have h8 := hyp 3 n S x y Nat.prime_three h hg
  have hc := card_mod_three h
  by_cases hd : 3 ∣ n
  · obtain ⟨t, rfl⟩ := hd
    rw [show 3 * t * (3 * t) = 3 * (t * (3 * t)) by ring] at hc
    simp only [dvd_mul_right, ite_true]
    omega
  · have hsq : n * n % 3 = 1 := by
      have h' : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rw [Nat.mul_mod]
      rcases h' with h' | h' <;> rw [h']
    simp only [hd, ite_false]
    omega

/-- Removing at most five tiles cannot multiply the gcd by a prime that divides
both reduced board sides. -/
theorem delete_five_of_dvd (h : Rect W H S x y) {D : Finset ℕ} (hc : D.card ≤ 5)
    {p : ℕ} (pp : p.Prime) (hW : p * S.gcd id ∣ W) (hH : p * S.gcd id ∣ H) :
    ¬ p * S.gcd id ∣ (S \ D).gcd id := by
  obtain ⟨W', H', S', D', x', y', h', hg', eW, eH, -, hD', e, -⟩ := transfer h D
  have gpos := gcd_pos h
  intro hdvd
  rw [e, mul_comm p] at hdvd
  have hp : p ∣ (S' \ D').gcd id := (Nat.mul_dvd_mul_iff_left gpos).mp hdvd
  have hW' : p ∣ W' := by
    rw [mul_comm p] at hW
    rw [eW] at hW
    exact (Nat.mul_dvd_mul_iff_left gpos).mp hW
  have hH' : p ∣ H' := by
    rw [mul_comm p] at hH
    rw [eH] at hH
    exact (Nat.mul_dvd_mul_iff_left gpos).mp hH
  have h6 := six_nonmult h' hg' pp.two_le hW' hH'
  have sub : nonmult p S' ⊆ D' := by
    intro i hi
    obtain ⟨hiS, hni⟩ := mem_filter.mp hi
    by_contra hiD
    exact hni (hp.trans (Finset.gcd_dvd (f := id) (mem_sdiff.mpr ⟨hiS, hiD⟩)))
  have := card_le_card sub
  omega

end TileGcd
