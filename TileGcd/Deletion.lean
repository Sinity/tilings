module

public import TileGcd.Small

@[expose] public section

/-!
# Deleting tiles and the gcd of the remaining sides

`transfer` reduces statements about an arbitrary dissection to its primitive
quotient. `delete_two` shows that removing at most two tiles from a perfect
squared rectangle never changes the gcd of the sides. For square boards,
`delete_seven_two` shows that removing at most seven tiles cannot double it,
and `delete_seven_of` derives full invariance under seven deletions from the
explicit hypothesis `EightNonmultiples`, which is proved in `TileGcd.Nine`.
-/

namespace TileGcd
open Finset SquareParity

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- Deleting tiles from a dissection corresponds to deleting tiles from its
primitive quotient. -/
theorem transfer (h : Rect W H S x y) (D : Finset ℕ) :
    ∃ (W' H' : ℕ) (S' D' : Finset ℕ) (x' y' : ℕ → ℕ), Rect W' H' S' x' y' ∧
      S'.gcd id = 1 ∧ W = S.gcd id * W' ∧ H = S.gcd id * H' ∧ D' ⊆ S' ∧
      D'.card ≤ D.card ∧ (S \ D).gcd id = S.gcd id * (S' \ D').gcd id ∧
      S = S'.image (S.gcd id * ·) := by
  obtain ⟨W', H', S', x', y', h', hg', hW, hH, hS⟩ := scale h
  have gpos := gcd_pos h
  generalize S.gcd id = g at hW hH hS gpos ⊢
  refine ⟨W', H', S', S'.filter (fun j => g * j ∈ D), x', y', h', hg', hW, hH,
    filter_subset _ _, ?_, ?_, hS⟩
  · exact card_le_card_of_injOn (fun j => g * j) (fun j hj => (mem_filter.mp hj).2)
      (fun a _ b _ e => Nat.eq_of_mul_eq_mul_left gpos e)
  · have e : S \ D = (S' \ S'.filter (fun j => g * j ∈ D)).image (g * ·) := by
      ext i
      simp only [mem_sdiff, mem_image, mem_filter, not_and]
      constructor
      · rintro ⟨hi, hnD⟩
        rw [hS] at hi
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        exact ⟨j, ⟨hj, fun _ => hnD⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hn⟩, rfl⟩
        exact ⟨by rw [hS]; exact mem_image_of_mem _ hj, hn hj⟩
    rw [e, Finset.gcd_image]
    have := Finset.gcd_mul_left (s := S' \ S'.filter (fun j => g * j ∈ D)) (f := id) (a := g)
    simpa using this

/-- If every prime leaves more nonmultiples than tiles were deleted, the
remaining sides have gcd one. -/
lemma sdiff_gcd_eq_one {S' D' : Finset ℕ}
    (hcount : ∀ p, p.Prime → D'.card < (nonmult p S').card) : (S' \ D').gcd id = 1 := by
  by_contra hne1
  obtain ⟨p, pp, hp⟩ := Nat.exists_prime_and_dvd hne1
  have sub : nonmult p S' ⊆ D' := by
    intro i hi
    obtain ⟨hiS, hni⟩ := mem_filter.mp hi
    by_contra hiD
    exact hni (hp.trans (Finset.gcd_dvd (f := id) (mem_sdiff.mpr ⟨hiS, hiD⟩)))
  exact absurd (card_le_card sub) (not_le.mpr (hcount p pp))

/-- Removing at most two tiles from a perfect squared rectangle does not
change the gcd of the sides. -/
theorem delete_two (h : Rect W H S x y) {D : Finset ℕ} (hc : D.card ≤ 2) :
    (S \ D).gcd id = S.gcd id := by
  obtain ⟨W', H', S', D', x', y', h', hg', -, -, -, hD', e, -⟩ := transfer h D
  rw [e, sdiff_gcd_eq_one (fun p pp => ?_), mul_one]
  have := three_nonmult h' hg' pp.two_le
  omega

/-- The odd tiles are the nonmultiples of two. -/
lemma nonmult_two (S : Finset ℕ) : nonmult 2 S = odds S := by
  ext i
  simp only [nonmult, odds, mem_filter]
  constructor <;> rintro ⟨hi, ho⟩ <;> exact ⟨hi, by omega⟩

/-- Every primitive perfect squared square has at least eight odd tiles. -/
theorem eight_nonmult_two {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) :
    8 ≤ (nonmult 2 S).card := by
  have := lowerBound h.toTiling hg
  rw [nonmult_two]
  omega

/-- Removing at most seven tiles from a perfect squared square cannot double
the gcd of the sides. -/
theorem delete_seven_two {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 7) :
    ¬ 2 * S.gcd id ∣ (S \ D).gcd id := by
  obtain ⟨W', H', S', D', x', y', h', hg', hW, hH, -, hD', e, -⟩ :=
    transfer h D
  have gpos := gcd_pos h
  have hWH : W' = H' := Nat.eq_of_mul_eq_mul_left gpos (hW.symm.trans hH)
  subst hWH
  have lb := lowerBound h'.toTiling hg'
  intro hdvd
  rw [e, mul_comm 2] at hdvd
  have h2 : 2 ∣ (S' \ D').gcd id := (Nat.mul_dvd_mul_iff_left gpos).mp hdvd
  have sub : odds S' ⊆ D' := by
    intro i hi
    obtain ⟨hiS, hodd⟩ := mem_filter.mp hi
    by_contra hiD
    have hd : 2 ∣ i := h2.trans (Finset.gcd_dvd (f := id) (mem_sdiff.mpr ⟨hiS, hiD⟩))
    omega
  have := card_le_card sub
  omega

/-- In a primitive perfect squared square every prime fails to divide at least
eight sides. The case `p = 2` is `eight_nonmult_two`; `TileGcd.Nine` treats odd
primes and proves the statement (`eightNonmultiples`). -/
def EightNonmultiples : Prop :=
  ∀ (p n : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ), p.Prime → Rect n n S x y → S.gcd id = 1 →
    8 ≤ (nonmult p S).card

/-- Seven-deletion invariance of the gcd, conditional on `EightNonmultiples`. -/
theorem delete_seven_of (hyp : EightNonmultiples) {n : ℕ} (h : Rect n n S x y)
    {D : Finset ℕ} (hc : D.card ≤ 7) : (S \ D).gcd id = S.gcd id := by
  obtain ⟨W', H', S', D', x', y', h', hg', hW, hH, -, hD', e, -⟩ :=
    transfer h D
  have gpos := gcd_pos h
  have hWH : W' = H' := Nat.eq_of_mul_eq_mul_left gpos (hW.symm.trans hH)
  subst hWH
  rw [e, sdiff_gcd_eq_one (fun p pp => ?_), mul_one]
  have := hyp p W' S' x' y' pp h' hg'
  omega

end TileGcd
