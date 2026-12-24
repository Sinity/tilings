module

public import SquareParity
public import TileGcd.Nine

/-!
# At least eight sides that are not multiples

If a modulus divides both sides of a primitive rectangle, then at least eight sides of tiles are
not multiples of it. In a primitive square at least eight sides are odd, and at least nine if the
side of the square is odd.
-/

@[expose] public section

namespace TileGcd
open Finset

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- If `m ≥ 2` divides both sides of a primitive perfect squared rectangle, at least eight sides
are not multiples of `m`. -/
theorem eight_nonmult_of_dvd (h : Rect W H S x y) (hg : S.gcd id = 1) {m : ℕ} (hm : 2 ≤ m)
    (hW : m ∣ W) (hH : m ∣ H) : 8 ≤ (nonmult m S).card := by
  have pp := Nat.minFac_prime (by omega : m ≠ 1)
  have hd := Nat.minFac_dvd m
  suffices h8 : 8 ≤ (nonmult m.minFac S).card from
    h8.trans (card_le_card fun i hi ↦ mem_filter.mpr
      ⟨(mem_filter.mp hi).1, fun hi' ↦ (mem_filter.mp hi).2 (hd.trans hi')⟩)
  by_cases h2 : m.minFac = 2
  · -- the number of odd sides is divisible by four, and it is at least six
    rw [h2] at hd ⊢
    have h6 := six_nonmult h hg le_rfl (hd.trans hW) (hd.trans hH)
    have h4 := area_mod_four S
    have h0 : 4 ∣ W * H := mul_dvd_mul (hd.trans hW) (hd.trans hH)
    rw [h.area] at h4
    omega
  · have := nine_nonmult_of_dvd h hg pp h2 (hd.trans hW) (hd.trans hH)
    omega

/-- In a primitive perfect squared square of side `n`, at least eight sides are odd, and at least
nine if `n` is odd. -/
theorem eight_nine {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) :
    8 + n % 2 ≤ (nonmult 2 S).card := by
  rw [nonmult_two]
  exact SquareParity.lowerBound h.toTiling hg

/-- A primitive perfect squared square of side 139 with exactly nine odd sides, so `eight_nine` is
sharp for odd `n`. -/
theorem Witness.nine_odd : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 139 139 S x y ∧ S.gcd id = 1 ∧ (nonmult 2 S).card = 9 := by
  obtain ⟨S, x, y, ⟨h0, h2, hf, ha, hs⟩, hg, hc⟩ := SquareParity.example139
  exact ⟨S, x, y, ⟨h0, h0, h2, hf, ha, hs.trans (sq 139)⟩, hg, by rw [nonmult_two, hc]⟩

end TileGcd
