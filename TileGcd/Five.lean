module

public import TileGcd.Mod3
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum.Basic

@[expose] public section

/-!
# Six nonmultiples of every prime on a square board

`six_nonmult_sq`: in a primitive perfect squared square, every prime fails to
divide at least six sides. Hence `delete_five`: deleting at most five tiles
from a perfect squared square never changes the gcd of the sides.

The case where the prime divides the side is `six_nonmult`, and the prime two
is `eight_nonmult_two`. This file treats an odd prime `p` that does not divide
the side. Write `r` for the residue of the side. Every unit column and row
meets nonmultiples of total residue `r`, and the squared residues of the
nonmultiples sum to `r ^ 2`.

* If every nonmultiple has residue `r` and there are at most five, one axis
  has only singleton sections. Counting sides gives singletons on the other
  axis too, and then the tile starting where the first one ends has a left
  coordinate that is both zero and nonzero modulo `p` (`same_absurd`).
* Otherwise let `C` be the longest nonmultiple of residue different from `r`.
  It is never alone, and a partner of residue `r` forces a third tile, so `C`
  has two partners on each axis (`two_partners`) and there are exactly five
  nonmultiples. On each axis the two partners either both cover `C` or split
  it (`dich`). The squared residues then exclude every combination, except
  that two partners may be forced to have the same projection, hence the same
  side (`six_nonmult_of_residue`).

`six_nonmult_of_residue` and `six_nonmult_rect` hold for rectangles whose two
sides are congruent modulo `p`.
-/

namespace TileGcd
open Finset SquareParity

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

lemma two_ne_zero_zmod {p : ℕ} (pp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro e
  have e' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast e
  have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp e'
  have := Nat.le_of_dvd (by norm_num) hd
  have := pp.two_le
  omega

/-- Modulo `m`, the squared sides of the nonmultiples sum to the board area. -/
theorem areaMod (h : Rect W H S x y) (m : ℕ) :
    ∑ i ∈ nonmult m S, (i : ZMod m) ^ 2 = (W : ZMod m) * (H : ZMod m) := by
  have e := congrArg (Nat.cast : ℕ → ZMod m) h.area
  push_cast at e
  rw [← e, nonmult, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hd
  · rw [(CharP.cast_eq_zero_iff (ZMod m) m i).mpr hd]
    ring
  · rfl

/-- Double counting: the unit sections of a family against its sides. -/
lemma dcount {n : ℕ} {O : Finset ℕ} {z : ℕ → ℕ} (hf : ∀ i ∈ O, z i + i ≤ n) :
    ∑ c ∈ range n, (cut O z c).card = ∑ i ∈ O, i := by
  simp only [cut, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have e : (range n).filter (fun c => c ∈ seg z i) = seg z i := by
    ext c
    simp only [mem_filter, mem_range, mem_seg]
    have := hf i hi
    omega
  rw [← card_filter, e, seg_card]

/-- A nonmultiple that is alone on a unit row starts at a multiple of `m`. -/
lemma alone_x (h : Rect W H S x y) (m : ℕ) {i q : ℕ}
    (hE : cut (nonmult m S) y q = {i}) : (x i : ZMod m) = 0 := by
  have hi : i ∈ cut (nonmult m S) y q := by
    rw [hE]
    exact mem_singleton_self i
  obtain ⟨hiO, hq⟩ := mem_filter.mp hi
  have e := leftMod h m (mem_filter.mp hiO).1 hq
  have hempty : (cut (nonmult m S) y q).filter (fun j => x j < x i) = ∅ := by
    rw [hE]
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    rw [mem_singleton.mp hj1] at hj2
    exact lt_irrefl _ hj2
  rw [hempty, sum_empty] at e
  exact e.symm

/-- On a square board the nonmultiples cannot meet every unit row exactly once
and every unit column at least once. -/
lemma rows_single_absurd {n m : ℕ} (h : Rect n n S x y)
    (hrow : ∀ q < n, (cut (nonmult m S) y q).card = 1)
    (hpos : ∀ c < n, 1 ≤ (cut (nonmult m S) x c).card) : False := by
  have sub : nonmult m S ⊆ S := filter_subset _ _
  have fx : ∀ i ∈ nonmult m S, x i + i ≤ n := fun i hi => (h.fits i (sub hi)).2.1
  have fy : ∀ i ∈ nonmult m S, y i + i ≤ n := fun i hi => (h.fits i (sub hi)).2.2
  have tot : ∑ c ∈ range n, (cut (nonmult m S) x c).card = n := by
    have e : ∑ q ∈ range n, (cut (nonmult m S) y q).card = ∑ _q ∈ range n, 1 :=
      sum_congr rfl (fun q hq => hrow q (mem_range.mp hq))
    rw [dcount fx, ← dcount fy, e]
    simp
  have hcol : ∀ c < n, (cut (nonmult m S) x c).card = 1 := by
    intro c hc
    by_contra hne
    have hlt : ∑ _c ∈ range n, 1 < ∑ c ∈ range n, (cut (nonmult m S) x c).card :=
      sum_lt_sum (fun c' hc' => hpos c' (mem_range.mp hc'))
        ⟨c, mem_range.mpr hc, by have := hpos c hc; omega⟩
    rw [tot] at hlt
    simp at hlt
  have npos := h.posW
  -- the tile on the first column
  obtain ⟨t0, h0⟩ := card_eq_one.mp (hcol 0 npos)
  have t0mem : t0 ∈ cut (nonmult m S) x 0 := by
    rw [h0]
    exact mem_singleton_self _
  obtain ⟨t0O, t0seg⟩ := mem_filter.mp t0mem
  have t0x := mem_seg.mp t0seg
  obtain ⟨t0pos, t0fx, t0fy⟩ := h.fits t0 (sub t0O)
  have t0lt : t0 < n := by
    obtain ⟨j, hj, hjt⟩ := exists_mem_ne (by have := h.nontrivial; omega : 1 < S.card) t0
    have fj := h.fits j hj
    have sep := h.apart t0 (sub t0O) j hj (Ne.symm hjt)
    omega
  -- the tile on the column where it ends
  obtain ⟨t1, h1⟩ := card_eq_one.mp (hcol t0 t0lt)
  have t1mem : t1 ∈ cut (nonmult m S) x t0 := by
    rw [h1]
    exact mem_singleton_self _
  obtain ⟨t1O, t1seg⟩ := mem_filter.mp t1mem
  have t1x := mem_seg.mp t1seg
  have hprev : t0 - 1 ∉ seg x t1 := by
    intro hh
    obtain ⟨w, hw⟩ := card_eq_one.mp (hcol (t0 - 1) (by omega))
    have m0 : t0 ∈ cut (nonmult m S) x (t0 - 1) :=
      mem_filter.mpr ⟨t0O, mem_seg.mpr (by omega)⟩
    have m1 : t1 ∈ cut (nonmult m S) x (t0 - 1) := mem_filter.mpr ⟨t1O, hh⟩
    rw [hw] at m0 m1
    have e : t1 = t0 := (mem_singleton.mp m1).trans (mem_singleton.mp m0).symm
    subst e
    omega
  have t1start : x t1 = t0 := by
    rw [mem_seg] at hprev
    omega
  obtain ⟨t1pos, t1fx, t1fy⟩ := h.fits t1 (sub t1O)
  obtain ⟨w, hw⟩ := card_eq_one.mp (hrow (y t1) (by omega))
  have t1row : t1 ∈ cut (nonmult m S) y (y t1) :=
    mem_filter.mpr ⟨t1O, mem_seg.mpr (by omega)⟩
  have ew : w = t1 := by
    rw [hw] at t1row
    exact (mem_singleton.mp t1row).symm
  rw [ew] at hw
  have z := alone_x h m hw
  rw [t1start] at z
  exact cast_ne_zero t0O z

/-- On a square board whose side is nonzero modulo an odd prime, at most five
nonmultiples cannot all be congruent to the side. -/
lemma same_absurd {n p : ℕ} (h : Rect n n S x y) (hc : (nonmult p S).card ≤ 5)
    {r : ZMod p} (hn : (n : ZMod p) = r) (hr : r ≠ 0) (h2 : (2 : ZMod p) * r ≠ 0)
    (hall : ∀ i ∈ nonmult p S, (i : ZMod p) = r) : False := by
  have sub : nonmult p S ⊆ S := filter_subset _ _
  have colS : ∀ c < n, ∑ i ∈ cut (nonmult p S) x c, (i : ZMod p) = r :=
    fun c hc => (colMod h p hc).trans hn
  have rowS : ∀ q < n, ∑ i ∈ cut (nonmult p S) y q, (i : ZMod p) = r :=
    fun q hq => (rowMod h p hq).trans hn
  -- a section with at most three tiles is a singleton
  have small : ∀ (z : ℕ → ℕ) (c : ℕ), ∑ i ∈ cut (nonmult p S) z c, (i : ZMod p) = r →
      (cut (nonmult p S) z c).card ≤ 3 → (cut (nonmult p S) z c).card = 1 := by
    intro z c e hle
    have e' : ∑ i ∈ cut (nonmult p S) z c, (i : ZMod p) = ∑ _i ∈ cut (nonmult p S) z c, r :=
      sum_congr rfl (fun i hi => hall i (mem_filter.mp hi).1)
    rw [e', sum_const, nsmul_eq_mul] at e
    generalize (cut (nonmult p S) z c).card = k at e hle ⊢
    interval_cases k <;> push_cast at e
    · exact absurd (by linear_combination -e) hr
    · rfl
    · exact absurd (by linear_combination e) hr
    · exact absurd (by linear_combination e) h2
  have pos : ∀ (z : ℕ → ℕ) (c : ℕ), ∑ i ∈ cut (nonmult p S) z c, (i : ZMod p) = r →
      1 ≤ (cut (nonmult p S) z c).card := by
    intro z c e
    by_contra h0
    have hemp : cut (nonmult p S) z c = ∅ := card_eq_zero.mp (by omega)
    rw [hemp, sum_empty] at e
    exact hr e.symm
  by_cases big : ∃ c < n, 4 ≤ (cut (nonmult p S) x c).card
  · obtain ⟨c, hc', h4⟩ := big
    refine rows_single_absurd h (fun q hq => small y q (rowS q hq) ?_)
      (fun c' hc'' => pos x c' (colS c' hc''))
    have m1 := meet h sub c q
    rw [inter_comm] at m1
    have e1 := card_inter_add_card_sdiff (cut (nonmult p S) y q) (cut (nonmult p S) x c)
    have sub2 : cut (nonmult p S) x c ⊆ nonmult p S := filter_subset _ _
    have e2 := card_sdiff_add_card_eq_card sub2
    have e3 : (cut (nonmult p S) y q \ cut (nonmult p S) x c).card ≤
        (nonmult p S \ cut (nonmult p S) x c).card :=
      card_le_card (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _))
    omega
  · push Not at big
    exact rows_single_absurd h.swap
      (fun c hc' => small x c (colS c hc') (by have := big c hc'; omega))
      (fun q hq => pos y q (rowS q hq))

/-- A tile whose residue differs from the section sum `r`, and which is the
longest such tile, shares unit sections with two other tiles. -/
lemma two_partners {p n C : ℕ} {O : Finset ℕ} {z : ℕ → ℕ} {r : ZMod p}
    (sec : ∀ c < n, ∑ i ∈ cut O z c, (i : ZMod p) = r)
    (hC : C ∈ O) (hCr : (C : ZMod p) ≠ r) (hC0 : (C : ZMod p) ≠ 0)
    (hmax : ∀ j ∈ O, (j : ZMod p) ≠ r → j ≤ C) (hp : 0 < C) (hf : z C + C ≤ n) :
    ∃ a ∈ O, ∃ b ∈ O, a ≠ b ∧ a ≠ C ∧ b ≠ C ∧
      (∃ c, C ∈ cut O z c ∧ a ∈ cut O z c) ∧ (∃ c, C ∈ cut O z c ∧ b ∈ cut O z c) := by
  have hl : C ∈ cut O z (z C) := mem_filter.mpr ⟨hC, mem_seg.mpr (by omega)⟩
  have hr : C ∈ cut O z (z C + C - 1) := mem_filter.mpr ⟨hC, mem_seg.mpr (by omega)⟩
  have ns : ∀ c < n, cut O z c ≠ {C} := by
    intro c hc e
    have s := sec c hc
    rw [e, sum_singleton] at s
    exact hCr s
  obtain ⟨a, ha, haC⟩ := partner hl (ns (z C) (by omega))
  by_cases har : (a : ZMod p) = r
  · -- a partner of residue `r` needs a third tile on the same section
    have ne2 : cut O z (z C) ≠ {C, a} := by
      intro e
      have s := sec (z C) (by omega)
      rw [e, sum_pair (Ne.symm haC), har] at s
      exact hC0 (by linear_combination s)
    obtain ⟨b, hb, hbC, hba⟩ : ∃ b ∈ cut O z (z C), b ≠ C ∧ b ≠ a := by
      by_contra hcon
      apply ne2
      ext j
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hj
        by_cases hjC : j = C
        · exact Or.inl hjC
        · right
          by_contra hja
          exact hcon ⟨j, hj, hjC, hja⟩
      · intro hj
        rcases hj with e | e
        · rw [e]
          exact hl
        · rw [e]
          exact ha
    exact ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1, Ne.symm hba, haC, hbC,
      ⟨_, hl, ha⟩, ⟨_, hl, hb⟩⟩
  · -- a shorter partner at the first section does not reach the last one
    have hle := hmax a (mem_filter.mp ha).1 har
    obtain ⟨b, hb, hbC⟩ := partner hr (ns (z C + C - 1) (by omega))
    refine ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1, ?_, haC, hbC,
      ⟨_, hl, ha⟩, ⟨_, hr, hb⟩⟩
    intro hab
    rw [← hab] at hb
    have h1 := mem_seg.mp (mem_filter.mp ha).2
    have h2 := mem_seg.mp (mem_filter.mp hb).2
    omega

/-- Along one axis the two partners `a`, `b` of `C` either both cover the
projection of `C`, or exactly one of them meets each of its unit sections. -/
private lemma dich {F : Type*} [CommRing F] {n C a b d e : ℕ} {z : ℕ → ℕ}
    {ρC ρa ρb ρd ρe r : F}
    (sec : ∀ c < n, (if z a ≤ c ∧ c < z a + a then ρa else 0) +
      (if z b ≤ c ∧ c < z b + b then ρb else 0) +
      (if z d ≤ c ∧ c < z d + d then ρd else 0) +
      (if z e ≤ c ∧ c < z e + e then ρe else 0) +
      (if z C ≤ c ∧ c < z C + C then ρC else 0) = r)
    (Cf : z C + C ≤ n)
    (zd : z d + d ≤ z C ∨ z C + C ≤ z d) (ze : z e + e ≤ z C ∨ z C + C ≤ z e)
    (ha0 : ρa ≠ 0) (hb0 : ρb ≠ 0) (hCr : ρC ≠ r)
    {ca cb : ℕ} (hCa : z C ≤ ca ∧ ca < z C + C) (haa : z a ≤ ca ∧ ca < z a + a)
    (hCb : z C ≤ cb ∧ cb < z C + C) (hbb : z b ≤ cb ∧ cb < z b + b) :
    (ρC + ρa + ρb = r ∧ ∀ c, z C ≤ c ∧ c < z C + C →
        (z a ≤ c ∧ c < z a + a) ∧ (z b ≤ c ∧ c < z b + b)) ∨
    (ρa = r - ρC ∧ ρb = r - ρC ∧ ∀ c, z C ≤ c ∧ c < z C + C →
        ((z a ≤ c ∧ c < z a + a) ∨ (z b ≤ c ∧ c < z b + b)) ∧
        ¬ ((z a ≤ c ∧ c < z a + a) ∧ (z b ≤ c ∧ c < z b + b))) := by
  by_cases T : ∃ c, (z C ≤ c ∧ c < z C + C) ∧ (z a ≤ c ∧ c < z a + a) ∧
      (z b ≤ c ∧ c < z b + b)
  · left
    obtain ⟨c0, h0C, h0a, h0b⟩ := T
    have e0 : ρC + ρa + ρb = r := by
      have s := sec c0 (by omega)
      rw [ite_eq_left h0a, ite_eq_left h0b, ite_eq_left h0C] at s
      split_ifs at s <;> first | omega | linear_combination s
    refine ⟨e0, fun c hc => ?_⟩
    have s := sec c (by omega)
    rw [ite_eq_left hc] at s
    split_ifs at s <;> first
      | omega
      | exact absurd (by linear_combination e0 - s) ha0
      | exact absurd (by linear_combination e0 - s) hb0
      | exact absurd (by linear_combination s) hCr
  · right
    have nT : ∀ c, ¬ ((z C ≤ c ∧ c < z C + C) ∧ (z a ≤ c ∧ c < z a + a) ∧
        (z b ≤ c ∧ c < z b + b)) := fun c hc => T ⟨c, hc⟩
    have ea : ρa = r - ρC := by
      have s := sec ca (by omega)
      have := nT ca
      rw [ite_eq_left haa, ite_eq_left hCa] at s
      split_ifs at s <;> first | omega | linear_combination s
    have eb : ρb = r - ρC := by
      have s := sec cb (by omega)
      have := nT cb
      rw [ite_eq_left hbb, ite_eq_left hCb] at s
      split_ifs at s <;> first | omega | linear_combination s
    refine ⟨ea, eb, fun c hc => ?_⟩
    have s := sec c (by omega)
    have := nT c
    rw [ite_eq_left hc] at s
    split_ifs at s <;> first
      | omega
      | exact absurd (by linear_combination s) hCr

/-- Residues `2r, 2r, r, r, -r` with `5r = 0`: every unit section through the
first tile meets the second. -/
private lemma mixed_key {F : Type*} [CommRing F] {n C u v w w' : ℕ} {z : ℕ → ℕ} {r : F}
    (hr : r ≠ 0) (h2 : 2 * r ≠ 0) (h5 : 5 * r = 0)
    (sec : ∀ c < n, (if z u ≤ c ∧ c < z u + u then 2 * r else 0) +
      (if z v ≤ c ∧ c < z v + v then 2 * r else 0) +
      (if z w ≤ c ∧ c < z w + w then r else 0) +
      (if z w' ≤ c ∧ c < z w' + w' then r else 0) +
      (if z C ≤ c ∧ c < z C + C then -r else 0) = r)
    (zu : z u + u ≤ z C ∨ z C + C ≤ z u) :
    ∀ c < n, z u ≤ c ∧ c < z u + u → z v ≤ c ∧ c < z v + v := by
  intro c hc hu
  have s := sec c hc
  rw [ite_eq_left hu] at s
  split_ifs at s <;> first
    | omega
    | exact absurd (by linear_combination s) hr
    | exact absurd (by linear_combination s) h2
    | exact absurd (by linear_combination 2 * s - h5) hr

/-- Four equal residues `s` with `s ≠ r` and `2s ≠ r`, the last two tiles
disjoint: every unit section through the first tile meets the second. -/
private lemma eq_key {F : Type*} [CommRing F] {n C u v w w' : ℕ} {z : ℕ → ℕ} {r s ρC : F}
    (hs : s ≠ r) (h2 : 2 * s ≠ r)
    (sec : ∀ c < n, (if z u ≤ c ∧ c < z u + u then s else 0) +
      (if z v ≤ c ∧ c < z v + v then s else 0) +
      (if z w ≤ c ∧ c < z w + w then s else 0) +
      (if z w' ≤ c ∧ c < z w' + w' then s else 0) +
      (if z C ≤ c ∧ c < z C + C then ρC else 0) = r)
    (zu : z u + u ≤ z C ∨ z C + C ≤ z u)
    (ww : z w + w ≤ z w' ∨ z w' + w' ≤ z w) :
    ∀ c < n, z u ≤ c ∧ c < z u + u → z v ≤ c ∧ c < z v + v := by
  intro c hc hu
  have t := sec c hc
  rw [ite_eq_left hu] at t
  split_ifs at t <;> first
    | omega
    | exact absurd (by linear_combination t) hs
    | exact absurd (by linear_combination t) h2

/-- Two tiles meeting the same unit sections have the same side. -/
private lemma same_seg {n u v : ℕ} {z : ℕ → ℕ} (up : 0 < u) (vp : 0 < v)
    (uf : z u + u ≤ n) (vf : z v + v ≤ n)
    (k1 : ∀ c < n, z u ≤ c ∧ c < z u + u → z v ≤ c ∧ c < z v + v)
    (k2 : ∀ c < n, z v ≤ c ∧ c < z v + v → z u ≤ c ∧ c < z u + u) : u = v := by
  have a1 := k1 (z u) (by omega) (by omega)
  have a2 := k1 (z u + u - 1) (by omega) (by omega)
  have a3 := k2 (z v) (by omega) (by omega)
  have a4 := k2 (z v + v - 1) (by omega) (by omega)
  omega

set_option maxHeartbeats 4000000 in
/-- Let `p` be an odd prime and let the two sides of a perfect squared
rectangle be congruent and nonzero modulo `p`. If some side not divisible by
`p` is not congruent to the board sides, at least six sides are not divisible
by `p`. -/
theorem six_nonmult_of_residue {p : ℕ} [Fact p.Prime] (h : Rect W H S x y) (hp2 : p ≠ 2)
    (hWH : (W : ZMod p) = (H : ZMod p)) (hH0 : (H : ZMod p) ≠ 0)
    (hN : ∃ i ∈ nonmult p S, (i : ZMod p) ≠ (H : ZMod p)) : 6 ≤ (nonmult p S).card := by
  by_contra hlt
  have hcard : (nonmult p S).card ≤ 5 := by omega
  have sub : nonmult p S ⊆ S := filter_subset _ _
  have h2 := two_ne_zero_zmod (Fact.out : p.Prime) hp2
  have area := areaMod h p
  have colS : ∀ c < W, ∑ i ∈ cut (nonmult p S) x c, (i : ZMod p) = (H : ZMod p) :=
    fun c hc => colMod h p hc
  have rowS : ∀ q < H, ∑ i ∈ cut (nonmult p S) y q, (i : ZMod p) = (H : ZMod p) :=
    fun q hq => (rowMod h p hq).trans hWH
  rw [hWH] at area
  generalize (H : ZMod p) = r at hH0 hN area colS rowS
  have h2r : (2 : ZMod p) * r ≠ 0 := mul_ne_zero h2 hH0
  -- the longest tile whose residue is not `r`
  obtain ⟨i0, hi0, hi0r⟩ := hN
  have hNne : ((nonmult p S).filter fun i : ℕ => (i : ZMod p) ≠ r).Nonempty :=
    ⟨i0, mem_filter.mpr ⟨hi0, hi0r⟩⟩
  have hCN := max'_mem _ hNne
  have hmax' : ∀ j ∈ (nonmult p S).filter (fun i : ℕ => (i : ZMod p) ≠ r),
      j ≤ ((nonmult p S).filter fun i : ℕ => (i : ZMod p) ≠ r).max' hNne :=
    fun j hj => le_max' _ j hj
  generalize ((nonmult p S).filter fun i : ℕ => (i : ZMod p) ≠ r).max' hNne = C at hCN hmax'
  obtain ⟨hCO, hCr⟩ := mem_filter.mp hCN
  have hmax : ∀ j ∈ nonmult p S, (j : ZMod p) ≠ r → j ≤ C :=
    fun j hj hjr => hmax' j (mem_filter.mpr ⟨hj, hjr⟩)
  have hC0 := cast_ne_zero hCO
  have CS := sub hCO
  obtain ⟨Cpos, Cx, Cy⟩ := h.fits C CS
  -- its two partners on each axis
  obtain ⟨a, ha, b, hb, hab, haC, hbC, ⟨ca, hCa, haa⟩, ⟨cb, hCb, hbb⟩⟩ :=
    two_partners (z := x) colS hCO hCr hC0 hmax Cpos Cx
  obtain ⟨u, hu, v, hv, huv, huC, hvC, ⟨qu, hCu, huu⟩, ⟨qv, hCv, hvv⟩⟩ :=
    two_partners (z := y) rowS hCO hCr hC0 hmax Cpos Cy
  have aS := sub ha
  have bS := sub hb
  have uS := sub hu
  have vS := sub hv
  obtain ⟨apos, afx, afy⟩ := h.fits a aS
  obtain ⟨bpos, bfx, bfy⟩ := h.fits b bS
  obtain ⟨upos, ufx, ufy⟩ := h.fits u uS
  obtain ⟨vpos, vfx, vfy⟩ := h.fits v vS
  have hCa' := mem_seg.mp (mem_filter.mp hCa).2
  have haa' := mem_seg.mp (mem_filter.mp haa).2
  have hCb' := mem_seg.mp (mem_filter.mp hCb).2
  have hbb' := mem_seg.mp (mem_filter.mp hbb).2
  have hCu' := mem_seg.mp (mem_filter.mp hCu).2
  have huu' := mem_seg.mp (mem_filter.mp huu).2
  have hCv' := mem_seg.mp (mem_filter.mp hCv).2
  have hvv' := mem_seg.mp (mem_filter.mp hvv).2
  have sa := h.apart a aS C CS haC
  have sb := h.apart b bS C CS hbC
  have su := h.apart u uS C CS huC
  have sv := h.apart v vS C CS hvC
  have ya : y a + a ≤ y C ∨ y C + C ≤ y a := by omega
  have yb : y b + b ≤ y C ∨ y C + C ≤ y b := by omega
  have xu : x u + u ≤ x C ∨ x C + C ≤ x u := by omega
  have xv : x v + v ≤ x C ∨ x C + C ≤ x v := by omega
  clear sa sb su sv
  have hau : a ≠ u := by
    intro e0
    rw [e0] at ya haa'
    omega
  have hav : a ≠ v := by
    intro e0
    rw [e0] at ya haa'
    omega
  have hbu : b ≠ u := by
    intro e0
    rw [e0] at yb hbb'
    omega
  have hbv : b ≠ v := by
    intro e0
    rw [e0] at yb hbb'
    omega
  have hOeq : nonmult p S = {a, b, u, v, C} := by
    symm
    apply eq_of_subset_of_card_le
    · intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> assumption
    · have e5 : ({a, b, u, v, C} : Finset ℕ).card = 5 := by
        simp [hab, hau, hav, haC, hbu, hbv, hbC, huv, huC, hvC]
      omega
  have expand : ∀ f : ℕ → ZMod p,
      ∑ j ∈ ({a, b, u, v, C} : Finset ℕ), f j = f a + f b + f u + f v + f C := by
    intro f
    rw [sum_insert (by simp [hab, hau, hav, haC]), sum_insert (by simp [hbu, hbv, hbC]),
      sum_insert (by simp [huv, huC]), sum_pair hvC]
    ring
  have col : ∀ c < W, (if x a ≤ c ∧ c < x a + a then (a : ZMod p) else 0) +
      (if x b ≤ c ∧ c < x b + b then (b : ZMod p) else 0) +
      (if x u ≤ c ∧ c < x u + u then (u : ZMod p) else 0) +
      (if x v ≤ c ∧ c < x v + v then (v : ZMod p) else 0) +
      (if x C ≤ c ∧ c < x C + C then (C : ZMod p) else 0) = r := by
    intro c hc
    have s := colS c hc
    rw [hOeq, cut, sum_filter] at s
    simpa only [expand, mem_seg] using s
  have row : ∀ q < H, (if y u ≤ q ∧ q < y u + u then (u : ZMod p) else 0) +
      (if y v ≤ q ∧ q < y v + v then (v : ZMod p) else 0) +
      (if y a ≤ q ∧ q < y a + a then (a : ZMod p) else 0) +
      (if y b ≤ q ∧ q < y b + b then (b : ZMod p) else 0) +
      (if y C ≤ q ∧ q < y C + C then (C : ZMod p) else 0) = r := by
    intro q hq
    have s := rowS q hq
    rw [hOeq, cut, sum_filter] at s
    simp only [expand, mem_seg] at s
    linear_combination s
  rw [hOeq] at area
  simp only [expand] at area
  have na := cast_ne_zero ha
  have nb := cast_ne_zero hb
  have nu := cast_ne_zero hu
  have nv := cast_ne_zero hv
  -- a tile at least as long as `C` has residue `r`
  have long : ∀ j ∈ nonmult p S, j ≠ C → C ≤ j → (j : ZMod p) = r := by
    intro j hj hne hle
    by_contra hjr
    have := hmax j hj hjr
    omega
  rcases dich col Cx xu xv na nb hCr hCa' haa' hCb' hbb' with ⟨sx, Tx⟩ | ⟨ea, eb, Px⟩
  · have t1 := Tx (x C) (by omega)
    have t2 := Tx (x C + C - 1) (by omega)
    have la := long a ha haC (by omega)
    have lb := long b hb hbC (by omega)
    have eC : (C : ZMod p) = -r := by
      rw [la, lb] at sx
      linear_combination sx
    rcases dich row Cy ya yb nu nv hCr hCu' huu' hCv' hvv' with ⟨sy, Ty⟩ | ⟨eu, ev, Py⟩
    · -- four tiles of residue `r` around one of residue `-r`
      have t3 := Ty (y C) (by omega)
      have t4 := Ty (y C + C - 1) (by omega)
      have lu := long u hu huC (by omega)
      have lv := long v hv hvC (by omega)
      rw [la, lb, lu, lv, eC] at area
      have sq : (2 * r) * (2 * r) = 0 := by linear_combination area
      exact h2r (mul_self_eq_zero.mp sq)
    · -- residues `r, r, 2r, 2r, -r`: then `5r = 0` and `u`, `v` share their columns
      have eu' : (u : ZMod p) = 2 * r := by
        rw [eu, eC]
        ring
      have ev' : (v : ZMod p) = 2 * r := by
        rw [ev, eC]
        ring
      rw [la, lb, eu', ev', eC] at area
      have h10 : (2 * r) * (5 * r) = 0 := by linear_combination area
      have h5 : 5 * r = 0 := (mul_eq_zero.mp h10).resolve_left h2r
      have k1 := mixed_key (z := x) (C := C) (u := u) (v := v) (w := a) (w' := b)
        hH0 h2r h5
        (fun c hc => by
          have s := col c hc
          rw [la, lb, eu', ev', eC] at s
          linear_combination s) xu
      have k2 := mixed_key (z := x) (C := C) (u := v) (v := u) (w := a) (w' := b)
        hH0 h2r h5
        (fun c hc => by
          have s := col c hc
          rw [la, lb, eu', ev', eC] at s
          linear_combination s) xv
      exact huv (same_seg upos vpos ufx vfx k1 k2)
  · rcases dich row Cy ya yb nu nv hCr hCu' huu' hCv' hvv' with ⟨sy, Ty⟩ | ⟨eu, ev, Py⟩
    · -- the same with the axes exchanged
      have t3 := Ty (y C) (by omega)
      have t4 := Ty (y C + C - 1) (by omega)
      have lu := long u hu huC (by omega)
      have lv := long v hv hvC (by omega)
      have eC : (C : ZMod p) = -r := by
        rw [lu, lv] at sy
        linear_combination sy
      have ea' : (a : ZMod p) = 2 * r := by
        rw [ea, eC]
        ring
      have eb' : (b : ZMod p) = 2 * r := by
        rw [eb, eC]
        ring
      rw [ea', eb', lu, lv, eC] at area
      have h10 : (2 * r) * (5 * r) = 0 := by linear_combination area
      have h5 : 5 * r = 0 := (mul_eq_zero.mp h10).resolve_left h2r
      have k1 := mixed_key (z := y) (C := C) (u := a) (v := b) (w := u) (w' := v)
        hH0 h2r h5
        (fun q hq => by
          have s := row q hq
          rw [ea', eb', lu, lv, eC] at s
          linear_combination s) ya
      have k2 := mixed_key (z := y) (C := C) (u := b) (v := a) (w := u) (w' := v)
        hH0 h2r h5
        (fun q hq => by
          have s := row q hq
          rw [ea', eb', lu, lv, eC] at s
          linear_combination s) yb
      exact hab (same_seg apos bpos afy bfy k1 k2)
    · -- all four partners have residue `r - C`
      have hs : r - (C : ZMod p) ≠ r := fun e0 => hC0 (by linear_combination -e0)
      rw [ea, eb, eu, ev] at area
      by_cases two : 2 * (r - (C : ZMod p)) = r
      · -- five equal residues contradict the area
        have sq : (C : ZMod p) * (C : ZMod p) = 0 := by
          linear_combination area - (3 * r - 2 * (C : ZMod p)) * two
        exact hC0 (mul_self_eq_zero.mp sq)
      · -- otherwise `u`, `v` share their columns
        have nab : x a + a ≤ x b ∨ x b + b ≤ x a := by
          have p1 := Px (x a)
          have p2 := Px (x b)
          have p3 := Px (x C)
          omega
        have k1 := eq_key (z := x) (C := C) (u := u) (v := v) (w := a) (w' := b)
          (ρC := (C : ZMod p)) hs two
          (fun c hc => by
            have s := col c hc
            rw [ea, eb, eu, ev] at s
            linear_combination s) xu nab
        have k2 := eq_key (z := x) (C := C) (u := v) (v := u) (w := a) (w' := b)
          (ρC := (C : ZMod p)) hs two
          (fun c hc => by
            have s := col c hc
            rw [ea, eb, eu, ev] at s
            linear_combination s) xv nab
        exact huv (same_seg upos vpos ufx vfx k1 k2)

/-- On a square board, an odd prime that does not divide the side fails to
divide at least six sides. Primitivity is not needed. -/
theorem six_nonmult_coprime {n p : ℕ} (h : Rect n n S x y) (pp : p.Prime) (hp2 : p ≠ 2)
    (hn : ¬ p ∣ n) : 6 ≤ (nonmult p S).card := by
  have := Fact.mk pp
  have hH0 : (n : ZMod p) ≠ 0 := fun e => hn ((CharP.cast_eq_zero_iff (ZMod p) p n).mp e)
  by_cases hN : ∃ i ∈ nonmult p S, (i : ZMod p) ≠ (n : ZMod p)
  · exact six_nonmult_of_residue h hp2 rfl hH0 hN
  · push Not at hN
    by_contra hlt
    exact same_absurd h (by omega) rfl hH0 (mul_ne_zero (two_ne_zero_zmod pp hp2) hH0) hN

/-- In a primitive perfect squared square, every prime fails to divide at
least six sides. -/
theorem six_nonmult_sq {n p : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) (pp : p.Prime) :
    6 ≤ (nonmult p S).card := by
  by_cases hp2 : p = 2
  · subst hp2
    have := eight_nonmult_two h hg
    omega
  · by_cases hn : p ∣ n
    · exact six_nonmult h hg pp.two_le hn hn
    · exact six_nonmult_coprime h pp hp2 hn

/-- The same for every modulus `m ≥ 2`, prime or not. -/
theorem six_nonmult_sq_modulus {n m : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1)
    (hm : 2 ≤ m) : 6 ≤ (nonmult m S).card := by
  have pp := Nat.minFac_prime (by omega : m ≠ 1)
  have hsub : nonmult m.minFac S ⊆ nonmult m S := by
    intro i hi
    obtain ⟨hiS, hni⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, fun hd => hni ((Nat.minFac_dvd m).trans hd)⟩
  exact (six_nonmult_sq h hg pp).trans (card_le_card hsub)

/-- Removing at most five tiles from a perfect squared square does not change
the gcd of the sides. -/
theorem delete_five {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 5) :
    (S \ D).gcd id = S.gcd id := by
  obtain ⟨W', H', S', D', x', y', h', hg', hW, hH, -, hD', e, -⟩ :=
    transfer h D
  have gpos := gcd_pos h
  have hWH : W' = H' := Nat.eq_of_mul_eq_mul_left gpos (hW.symm.trans hH)
  subst hWH
  rw [e, sdiff_gcd_eq_one (fun p pp => ?_), mul_one]
  have := six_nonmult_sq h' hg' pp
  omega

/-- A primitive perfect squared square of side prime to three has at least
seven sides not divisible by three. -/
theorem seven_nonmult_three {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1)
    (hn : ¬ 3 ∣ n) : 7 ≤ (nonmult 3 S).card := by
  have h6 := six_nonmult_sq h hg Nat.prime_three
  have h4 := (four_nonmult_three h hg hn).2
  omega

/-- A primitive perfect squared rectangle whose sides are congruent modulo a
prime `p ≥ 5` has at least six sides not divisible by `p`. -/
theorem six_nonmult_rect {p : ℕ} (h : Rect W H S x y) (hg : S.gcd id = 1) (pp : p.Prime)
    (hp5 : 5 ≤ p) (hWH : W % p = H % p) : 6 ≤ (nonmult p S).card := by
  have := Fact.mk pp
  have hWH' : (W : ZMod p) = (H : ZMod p) := by
    rw [← ZMod.natCast_mod W p, ← ZMod.natCast_mod H p, hWH]
  by_cases hH : p ∣ H
  · have hW : p ∣ W := Nat.dvd_of_mod_eq_zero (by rw [hWH]; exact Nat.mod_eq_zero_of_dvd hH)
    exact six_nonmult h hg pp.two_le hW hH
  · have hH0 : (H : ZMod p) ≠ 0 := fun e => hH ((CharP.cast_eq_zero_iff (ZMod p) p H).mp e)
    by_cases hN : ∃ i ∈ nonmult p S, (i : ZMod p) ≠ (H : ZMod p)
    · exact six_nonmult_of_residue h (by omega) hWH' hH0 hN
    · push Not at hN
      by_contra hlt
      have h3 := three_nonmult h hg pp.two_le
      have area := areaMod h p
      have e1 : ∑ i ∈ nonmult p S, (i : ZMod p) ^ 2 =
          ∑ _i ∈ nonmult p S, (H : ZMod p) ^ 2 :=
        sum_congr rfl (fun i hi => by rw [hN i hi])
      rw [e1, sum_const, nsmul_eq_mul, hWH'] at area
      have hsq : (H : ZMod p) * (H : ZMod p) ≠ 0 := mul_ne_zero hH0 hH0
      have hc1 : (((nonmult p S).card : ℕ) : ZMod p) = 1 := by
        apply mul_right_cancel₀ hsq
        linear_combination area
      have hd : p ∣ (nonmult p S).card - 1 := by
        apply (CharP.cast_eq_zero_iff (ZMod p) p _).mp
        rw [Nat.cast_sub (by omega), hc1]
        simp
      have := Nat.le_of_dvd (by omega) hd
      omega

end TileGcd
