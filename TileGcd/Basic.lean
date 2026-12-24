module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import SquareParity

@[expose] public section

/-!
# Perfect squared rectangles on the integer grid

Tiles are indexed by their distinct positive integer sides. `Rect W H S x y`
says that the squares with sides in `S` and lower left corners `(x i, y i)`
lie in the `W × H` board, have pairwise disjoint interiors and have total
area `W * H`. Hence they cover the board.

This file proves the section identities used everywhere else: every unit
column meets tiles of total side `H`, the tiles to the left of a tile on any
row through it have total side equal to its left coordinate, all coordinates
are multiples of the gcd of the sides, and the dissection can be divided by
that gcd.
-/

namespace TileGcd
open Finset SquareParity

/-- A nontrivial dissection of a `W × H` board by squares of distinct sides. -/
structure Rect (W H : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ) : Prop where
  posW : 0 < W
  posH : 0 < H
  nontrivial : 2 ≤ S.card
  fits : ∀ i ∈ S, 0 < i ∧ x i + i ≤ W ∧ y i + i ≤ H
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i
  area : (∑ i ∈ S, i ^ 2) = W * H

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- Exchange the two axes. -/
theorem Rect.swap (h : Rect W H S x y) : Rect H W S y x :=
  ⟨h.posH, h.posW, h.nontrivial, fun i hi => by have := h.fits i hi; omega,
   fun i hi j hj ne => by have := h.apart i hi j hj ne; omega,
   by rw [h.area, mul_comm]⟩

theorem Rect.ofTiling {n : ℕ} (h : Tiling n S x y) : Rect n n S x y :=
  ⟨h.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, sq]⟩

theorem Rect.toTiling {n : ℕ} (h : Rect n n S x y) : Tiling n S x y :=
  ⟨h.posW, h.nontrivial, h.fits, h.apart, by rw [h.area, sq]⟩

def cells (x y : ℕ → ℕ) (i : ℕ) : Finset (ℕ × ℕ) := seg x i ×ˢ seg y i

lemma cells_disjoint (h : Rect W H S x y) :
    (S : Set ℕ).PairwiseDisjoint (cells x y) := by
  intro i hi j hj ne
  have sep := h.apart i hi j hj ne
  apply Finset.disjoint_left.mpr
  rintro ⟨p,q⟩ a b
  simp only [cells,mem_product,seg,mem_Ico] at a b
  omega

lemma cover_cells (h : Rect W H S x y) :
    S.biUnion (cells x y) = range W ×ˢ range H := by
  apply eq_of_subset_of_card_le
  · rintro ⟨p,q⟩ hp
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hp
    have fit := h.fits i hi
    simp only [cells,mem_product,seg,mem_Ico] at e
    simp only [mem_product,mem_range]
    omega
  rw [card_biUnion (cells_disjoint h),card_product,card_range,card_range,← h.area]
  exact sum_le_sum fun i _ => by simp [cells,seg,card_product,Nat.card_Ico,sq]

/-- For a separable weight, sum over the whole board or first over each tile. -/
theorem weighted {R : Type*} [CommSemiring R] (h : Rect W H S x y) (f g : ℕ → R) :
    (∑ i ∈ S, (∑ p ∈ seg x i, f p) * (∑ q ∈ seg y i, g q)) =
      (∑ p ∈ range W, f p) * (∑ q ∈ range H, g q) := by
  have prod (A B : Finset ℕ) :
      (∑ u ∈ A ×ˢ B, f u.1 * g u.2) = (∑ p ∈ A, f p) * (∑ q ∈ B, g q) := by
    rw [sum_product,sum_mul]
    simp only [mul_sum]
  have eq := congrArg (fun C : Finset (ℕ × ℕ) => ∑ u ∈ C, f u.1 * g u.2) (cover_cells h)
  rw [sum_biUnion (cells_disjoint h)] at eq
  simpa only [cells,prod] using eq

lemma seg_card (z : ℕ → ℕ) (i : ℕ) : (seg z i).card = i := by simp [seg]

/-- The tiles meeting a unit column have total side `H`. -/
theorem colSum (h : Rect W H S x y) {c : ℕ} (hc : c < W) :
    ∑ i ∈ cut S x c, i = H := by
  have eq := weighted h (fun t => if t = c then (1:ℕ) else 0) (fun _ => 1)
  simp only [sum_ite_eq', sum_const, smul_eq_mul, mul_one, seg_card, card_range,
    mem_range, hc, ite_true, one_mul] at eq
  rw [← eq, cut, sum_filter]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

/-- The tiles meeting a unit row have total side `W`. -/
theorem rowSum (h : Rect W H S x y) {q : ℕ} (hq : q < H) :
    ∑ i ∈ cut S y q, i = W := colSum h.swap hq

private lemma count_all {a j b : ℕ} (h : a + j ≤ b) :
    (∑ p ∈ Ico a (a+j), if p < b then (1:ℕ) else 0) = j := by
  rw [sum_congr rfl (fun p hp => ite_eq_left (by have := mem_Ico.mp hp; omega))]
  simp

private lemma count_none {a j b : ℕ} (h : b ≤ a) :
    (∑ p ∈ Ico a (a+j), if p < b then (1:ℕ) else 0) = 0 :=
  sum_eq_zero fun p hp => ite_eq_right (by have := mem_Ico.mp hp; omega)

/-- On a unit row through tile `i`, the tiles to its left have total side `x i`. -/
theorem leftSum (h : Rect W H S x y) {i q : ℕ} (hi : i ∈ S) (hq : q ∈ seg y i) :
    ∑ j ∈ (cut S y q).filter (fun j => x j < x i), j = x i := by
  obtain ⟨ipos, ix, iy⟩ := h.fits i hi
  have hq' := mem_Ico.mp hq
  have qH : q < H := by omega
  have eq := weighted h (fun t => if t < x i then (1:ℕ) else 0)
    (fun t => if t = q then 1 else 0)
  have hR : (∑ p ∈ range W, if p < x i then (1:ℕ) else 0) = x i := by
    have e : (range W).filter (fun p => p < x i) = range (x i) := by
      ext p
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, e]
    simp
  simp only [sum_ite_eq', mem_range, qH, ite_true, mul_one] at eq
  rw [hR] at eq
  refine Eq.trans ?_ eq
  rw [sum_filter, cut, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  by_cases hjq : q ∈ seg y j
  · simp only [hjq, ite_true, mul_one]
    have hjq' := mem_Ico.mp hjq
    by_cases e : j = i
    · subst e
      simp only [lt_irrefl, ite_false]
      exact (count_none le_rfl).symm
    · have sep := h.apart i hi j hj (Ne.symm e)
      have jpos := (h.fits j hj).1
      by_cases hl : x j < x i
      · simp only [hl, ite_true]
        exact (count_all (by omega)).symm
      · simp only [hl, ite_false]
        exact (count_none (by omega)).symm
  · simp only [hjq, ite_false, mul_zero]

/-- Below a tile on any unit column through it. -/
theorem belowSum (h : Rect W H S x y) {i c : ℕ} (hi : i ∈ S) (hc : c ∈ seg x i) :
    ∑ j ∈ (cut S x c).filter (fun j => y j < y i), j = y i := leftSum h.swap hi hc

theorem gcd_pos (h : Rect W H S x y) : 0 < S.gcd id := by
  obtain ⟨i, hi⟩ : S.Nonempty := card_pos.mp (by have := h.nontrivial; omega)
  have ipos := (h.fits i hi).1
  have hd : S.gcd id ∣ i := Finset.gcd_dvd (f := id) hi
  exact Nat.pos_of_dvd_of_pos hd ipos

theorem gcd_dvd_x (h : Rect W H S x y) {i : ℕ} (hi : i ∈ S) : S.gcd id ∣ x i := by
  have hy : y i ∈ seg y i := mem_Ico.mpr ⟨le_rfl, by have := h.fits i hi; omega⟩
  rw [← leftSum h hi hy]
  exact dvd_sum fun j hj =>
    Finset.gcd_dvd (f := id) (mem_filter.mp (mem_filter.mp hj).1).1

theorem gcd_dvd_y (h : Rect W H S x y) {i : ℕ} (hi : i ∈ S) : S.gcd id ∣ y i :=
  gcd_dvd_x h.swap hi

theorem gcd_dvd_W (h : Rect W H S x y) : S.gcd id ∣ W := by
  rw [← rowSum h h.posH]
  exact dvd_sum fun j hj => Finset.gcd_dvd (f := id) (mem_filter.mp hj).1

theorem gcd_dvd_H (h : Rect W H S x y) : S.gcd id ∣ H := gcd_dvd_W h.swap

/-- Divide a dissection given in multiplied form by a positive factor. -/
theorem rescale {g W' H' : ℕ} {S' : Finset ℕ} {x' y' : ℕ → ℕ} (gpos : 0 < g)
    (h : Rect (g * W') (g * H') (S'.image (g * ·)) x y)
    (hx : ∀ j ∈ S', x (g * j) = g * x' j) (hy : ∀ j ∈ S', y (g * j) = g * y' j) :
    Rect W' H' S' x' y' := by
  have inj : Set.InjOn (fun j => g * j) (S' : Set ℕ) := fun a _ b _ e =>
    Nat.eq_of_mul_eq_mul_left gpos e
  have mem (j : ℕ) (hj : j ∈ S') : g * j ∈ S'.image (g * ·) := mem_image_of_mem _ hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos W' with e | e
    · have := h.posW; rw [e] at this; omega
    · exact e
  · rcases Nat.eq_zero_or_pos H' with e | e
    · have := h.posH; rw [e] at this; omega
    · exact e
  · have := h.nontrivial
    rwa [card_image_of_injOn inj] at this
  · intro j hj
    obtain ⟨p, fx, fy⟩ := h.fits _ (mem j hj)
    rw [hx j hj, ← mul_add] at fx
    rw [hy j hj, ← mul_add] at fy
    exact ⟨Nat.pos_of_ne_zero fun e => by rw [e] at p; omega,
      Nat.le_of_mul_le_mul_left fx gpos, Nat.le_of_mul_le_mul_left fy gpos⟩
  · intro i hi j hj ne
    have sep := h.apart _ (mem i hi) _ (mem j hj) (fun e => ne (inj hi hj e))
    rw [hx i hi, hx j hj, hy i hi, hy j hj, ← mul_add, ← mul_add, ← mul_add, ← mul_add] at sep
    rcases sep with s | s | s | s
    · exact Or.inl (Nat.le_of_mul_le_mul_left s gpos)
    · exact Or.inr (Or.inl (Nat.le_of_mul_le_mul_left s gpos))
    · exact Or.inr (Or.inr (Or.inl (Nat.le_of_mul_le_mul_left s gpos)))
    · exact Or.inr (Or.inr (Or.inr (Nat.le_of_mul_le_mul_left s gpos)))
  · have a := h.area
    rw [sum_image inj] at a
    have e : (∑ j ∈ S', (g * j) ^ 2) = (g * g) * ∑ j ∈ S', j ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e, show g * W' * (g * H') = (g * g) * (W' * H') by ring] at a
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos gpos gpos) a

/-- Every dissection is a positive multiple of a primitive one. -/
theorem scale (h : Rect W H S x y) :
    ∃ (W' H' : ℕ) (S' : Finset ℕ) (x' y' : ℕ → ℕ), Rect W' H' S' x' y' ∧ S'.gcd id = 1 ∧
      W = S.gcd id * W' ∧ H = S.gcd id * H' ∧ S = S'.image (S.gcd id * ·) := by
  have gpos := gcd_pos h
  set g := S.gcd id with hg
  have hd : ∀ i ∈ S, g * (i / g) = i := fun i hi =>
    Nat.mul_div_cancel' (Finset.gcd_dvd (f := id) hi)
  have hS : S = (S.image (· / g)).image (g * ·) := by
    rw [image_image]
    ext i
    constructor
    · intro hi
      exact mem_image.mpr ⟨i, hi, hd i hi⟩
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      show g * (j / g) ∈ S
      rw [hd j hj]
      exact hj
  have hW : W = g * (W / g) := (Nat.mul_div_cancel' (gcd_dvd_W h)).symm
  have hH : H = g * (H / g) := (Nat.mul_div_cancel' (gcd_dvd_H h)).symm
  have hmem : ∀ j ∈ S.image (· / g), g * j ∈ S := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact (hd i hi).symm ▸ hi
  have h' : Rect (W / g) (H / g) (S.image (· / g))
      (fun j => x (g * j) / g) (fun j => y (g * j) / g) := by
    refine rescale (x := x) (y := y) gpos ?_ ?_ ?_
    · rw [← hW, ← hH, ← hS]
      exact h
    · intro j hj
      exact (Nat.mul_div_cancel' (gcd_dvd_x h (hmem j hj))).symm
    · intro j hj
      exact (Nat.mul_div_cancel' (gcd_dvd_y h (hmem j hj))).symm
  refine ⟨_, _, _, _, _, h', ?_, hW, hH, hS⟩
  have e : g = g * (S.image (· / g)).gcd id := by
    conv_lhs => rw [hg, hS]
    rw [Finset.gcd_image]
    have := Finset.gcd_mul_left (s := S.image (· / g)) (f := id) (a := g)
    simpa using this
  exact (Nat.eq_of_mul_eq_mul_left gpos (by rw [mul_one]; exact e)).symm

end TileGcd
