module

public import TileGcd.Nine
public import TileGcd.Nonmultiples

@[expose] public section

/-!
# Eight deletions

By `delete_eight` no odd prime can enter the gcd of a perfect squared square when eight tiles are
deleted, and by `Repeated.delete_factor_le` the gcd grows at most by the factor `choose 8 4 = 70`.
Together: it is multiplied by a power of two that is at most 64.
-/

namespace TileGcd
open Finset

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- A dissection into different squares is a tiling indexed by its sides. -/
theorem Rect.squareTiling (h : Rect W H S x y) :
    Repeated.SquareTiling W H (fun i : S => i.1) (fun i => x i.1) (fun i => y i.1) where
  posW := h.posW
  posH := h.posH
  fits i := h.fits i.1 i.2
  apart i j ne := h.apart i.1 i.2 j.1 j.2 (Subtype.coe_injective.ne ne)
  area := by rw [← h.area]; exact sum_coe_sort S fun i => i ^ 2

/-- Deleting at most eight tiles from a perfect squared square multiplies the gcd of the sides
by one of `1, 2, 4, 8, 16, 32, 64`. -/
theorem delete_eight_two_pow {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 8) :
    ∃ k ≤ 6, (S \ D).gcd id = 2 ^ k * S.gcd id := by
  have odd {p : ℕ} (pp : p.Prime) (hp : p ≠ 2) := delete_eight h hc pp hp
  -- some tile remains, since otherwise every prime would divide the gcd of the remaining sides
  obtain ⟨j, hj⟩ : (S \ D).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro he
    exact odd Nat.prime_three (by norm_num) (by simp [he])
  obtain ⟨hjS, hjD⟩ := mem_sdiff.mp hj
  let A : Finset S := univ.filter fun i => i.1 ∈ D
  have hA : A ≠ univ := by
    intro e
    have hjA : (⟨j, hjS⟩ : S) ∈ A := by rw [e]; exact mem_univ _
    exact hjD (mem_filter.mp hjA).2
  have hcard : A.card ≤ 8 := (card_le_card_of_injOn Subtype.val
    (fun i hi => (mem_filter.mp hi).2) Subtype.coe_injective.injOn).trans hc
  obtain ⟨E, E0, E1, E2⟩ := Repeated.delete_factor_le h.squareTiling hA
  have g1 : (univ \ A).gcd (fun i : S => i.1) = (S \ D).gcd id := by
    refine Nat.dvd_antisymm (Finset.dvd_gcd fun i hi => ?_) (Finset.dvd_gcd fun i hi => ?_)
    · obtain ⟨hiS, hiD⟩ := mem_sdiff.mp hi
      exact Finset.gcd_dvd (f := fun i : S => i.1) (b := ⟨i, hiS⟩) (by simp [A, hiD])
    · exact Finset.gcd_dvd (f := id) (mem_sdiff.mpr ⟨i.2, by simpa [A] using hi⟩)
  have g2 : (univ : Finset S).gcd (fun i : S => i.1) = S.gcd id :=
    Nat.dvd_antisymm
      (Finset.dvd_gcd fun i hi => Finset.gcd_dvd (f := fun i : S => i.1) (mem_univ ⟨i, hi⟩))
      (Finset.dvd_gcd fun i _ => Finset.gcd_dvd (f := id) i.2)
  rw [g1, g2] at E2
  obtain ⟨q, hq⟩ : S.gcd id ∣ (S \ D).gcd id := Finset.gcd_mono sdiff_subset
  have gpos := gcd_pos h
  rw [hq, mul_comm] at E2
  have hqE : q ∣ E := (Nat.mul_dvd_mul_iff_right gpos).mp E2
  have hq70 : q ≤ 70 := (Nat.le_of_dvd E0 hqE).trans <| E1.trans <|
    (Nat.choose_le_choose _ hcard).trans <| (Nat.choose_le_middle _ 8).trans (by decide)
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd q with ⟨k, rfl⟩ | ⟨p, pp, hp, ho⟩
  · refine ⟨k, ?_, by rw [hq, mul_comm]⟩
    by_contra hk
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 7 ≤ k)
    omega
  · refine absurd ?_ (odd pp (by rintro rfl; exact absurd ho (by decide)))
    rw [hq, mul_comm p]
    exact Nat.mul_dvd_mul_left _ hp

end TileGcd
