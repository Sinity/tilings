module

public import TileGcd.Small

@[expose] public section

/-!
# Six nonmultiples when the modulus divides both board sides

`six_nonmult`: if `m ≥ 2` divides both sides of a primitive perfect squared
rectangle, at least six tiles have sides that are not multiples of `m`.
-/

namespace TileGcd
open Finset SquareParity

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- Refute membership in a segment by linear arithmetic. -/
local macro "seg_out" : tactic => `(tactic| (intro hh; have := mem_seg.mp hh; omega))
/-- Prove membership in a segment by linear arithmetic. -/
local macro "seg_in" : tactic => `(tactic| (apply mem_seg.mpr; omega))

private lemma sq_mod_four (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  by_cases he : n % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
    rw [hk, show (2*k)^2 = 4*k^2 by ring]
    omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by omega⟩
    rw [hk, show (2*k+1)^2 = 4*(k^2+k)+1 by ring]
    omega

/-- Modulo four, the total area counts the odd tiles. -/
lemma area_mod_four (S : Finset ℕ) :
    (∑ i ∈ S, i ^ 2) % 4 = (nonmult 2 S).card % 4 := by
  unfold nonmult
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, Nat.add_mod, ih, sq_mod_four, filter_insert]
    split
    · rw [card_insert_of_notMem (by simp [hi])]
      omega
    · omega

/-- The largest tile of a family without singleton sections has a partner on
its first and on its last unit section. -/
private lemma ends {n i : ℕ} {O : Finset ℕ} {z : ℕ → ℕ}
    (hi : i ∈ O) (hp : 0 < i) (hf : z i + i ≤ n)
    (hs : ∀ p < n, ∀ j, cut O z p ≠ {j}) :
    ∃ a ∈ O, ∃ b ∈ O, a ≠ i ∧ b ≠ i ∧ z i ∈ seg z a ∧ (z i + i - 1) ∈ seg z b := by
  have hl : i ∈ cut O z (z i) := mem_filter.mpr ⟨hi, mem_Ico.mpr (by omega)⟩
  have hr : i ∈ cut O z (z i + i - 1) := mem_filter.mpr ⟨hi, mem_Ico.mpr (by omega)⟩
  obtain ⟨a, ha, hai⟩ := partner hl (hs _ (by omega) i)
  obtain ⟨b, hb, hbi⟩ := partner hr (hs _ (by omega) i)
  exact ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1, hai, hbi,
    (mem_filter.mp ha).2, (mem_filter.mp hb).2⟩

set_option maxHeartbeats 4000000 in
/-- If `m ≥ 2` divides both sides of a primitive perfect squared rectangle, at
least six tiles have sides that are not multiples of `m`. -/
theorem six_nonmult (h : Rect W H S x y) (hg : S.gcd id = 1) {m : ℕ} (hm : 2 ≤ m)
    (hW : m ∣ W) (hH : m ∣ H) : 6 ≤ (nonmult m S).card := by
  have sub : nonmult m S ⊆ S := filter_subset _ _
  have ho := nonmult_nonempty hg hm
  have hH0 : (H : ZMod m) = 0 := (CharP.cast_eq_zero_iff (ZMod m) m H).mpr hH
  have hW0 : (W : ZMod m) = 0 := (CharP.cast_eq_zero_iff (ZMod m) m W).mpr hW
  have hx : ∀ p < W, ∀ j, cut (nonmult m S) x p ≠ {j} := by
    intro p hp j e
    have hj : j ∈ cut (nonmult m S) x p := by
      rw [e]
      exact mem_singleton_self j
    have hs := colMod h m hp
    rw [e, sum_singleton, hH0] at hs
    exact cast_ne_zero (mem_filter.mp hj).1 hs
  have hy : ∀ p < H, ∀ j, cut (nonmult m S) y p ≠ {j} := by
    intro p hp j e
    have hj : j ∈ cut (nonmult m S) y p := by
      rw [e]
      exact mem_singleton_self j
    have hs := rowMod h m hp
    rw [e, sum_singleton, hW0] at hs
    exact cast_ne_zero (mem_filter.mp hj).1 hs
  have h5 := five_nonmult h hg hm hW hH
  by_contra hlt
  have hcard : (nonmult m S).card = 5 := by omega
  -- the largest nonmultiple and its four partners
  have hi : (nonmult m S).max' ho ∈ nonmult m S := max'_mem _ ho
  have hmax : ∀ j ∈ nonmult m S, j ≤ (nonmult m S).max' ho := fun j hj => le_max' _ j hj
  generalize (nonmult m S).max' ho = i at hi hmax
  obtain ⟨ipos, ix, iy⟩ := h.fits i (sub hi)
  obtain ⟨a, ha, b, hb, hai, hbi, xa, xb⟩ := ends (z := x) hi ipos ix hx
  obtain ⟨c, hc, d, hd, hci, hdi, yc, yd⟩ := ends (z := y) hi ipos iy hy
  have xa' := mem_seg.mp xa
  have xb' := mem_seg.mp xb
  have yc' := mem_seg.mp yc
  have yd' := mem_seg.mp yd
  have la := hmax a ha
  have lb := hmax b hb
  have lc := hmax c hc
  have ld := hmax d hd
  obtain ⟨apos, ax, ay⟩ := h.fits a (sub ha)
  obtain ⟨bpos, bx, bY⟩ := h.fits b (sub hb)
  obtain ⟨cpos, cx, cy⟩ := h.fits c (sub hc)
  obtain ⟨dpos, dx, dy⟩ := h.fits d (sub hd)
  have sai := h.apart a (sub ha) i (sub hi) hai
  have sbi := h.apart b (sub hb) i (sub hi) hbi
  have sci := h.apart c (sub hc) i (sub hi) hci
  have sdi := h.apart d (sub hd) i (sub hi) hdi
  have yai : y a + a ≤ y i ∨ y i + i ≤ y a := by omega
  have ybi : y b + b ≤ y i ∨ y i + i ≤ y b := by omega
  have xci : x c + c ≤ x i ∨ x i + i ≤ x c := by omega
  have xdi : x d + d ≤ x i ∨ x i + i ≤ x d := by omega
  clear sai sbi sci sdi
  have hab : a ≠ b := by rintro rfl; omega
  have hcd : c ≠ d := by rintro rfl; omega
  have hac : a ≠ c := by rintro rfl; omega
  have had : a ≠ d := by rintro rfl; omega
  have hbc : b ≠ c := by rintro rfl; omega
  have hbd : b ≠ d := by rintro rfl; omega
  have hOeq : nonmult m S = {a, b, c, d, i} := by
    symm
    apply eq_of_subset_of_card_le
    · intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [hcard]
      apply le_of_eq
      symm
      simp [hab, hac, had, hai, hbc, hbd, hbi, hcd, hci, hdi]
  have expand : ∀ f : ℕ → ZMod m,
      ∑ j ∈ ({a, b, c, d, i} : Finset ℕ), f j = f a + f b + f c + f d + f i := by
    intro f
    rw [sum_insert (by simp [hab, hac, had, hai]), sum_insert (by simp [hbc, hbd, hbi]),
      sum_insert (by simp [hcd, hci]), sum_pair hdi]
    ring
  have col : ∀ p < W, (if p ∈ seg x a then (a : ZMod m) else 0) +
      (if p ∈ seg x b then (b : ZMod m) else 0) + (if p ∈ seg x c then (c : ZMod m) else 0) +
      (if p ∈ seg x d then (d : ZMod m) else 0) + (if p ∈ seg x i then (i : ZMod m) else 0)
      = 0 := by
    intro p hp
    have e := colMod h m hp
    rw [hOeq, cut, sum_filter, hH0] at e
    simpa only [expand] using e
  have row : ∀ p < H, (if p ∈ seg y a then (a : ZMod m) else 0) +
      (if p ∈ seg y b then (b : ZMod m) else 0) + (if p ∈ seg y c then (c : ZMod m) else 0) +
      (if p ∈ seg y d then (d : ZMod m) else 0) + (if p ∈ seg y i then (i : ZMod m) else 0)
      = 0 := by
    intro p hp
    have e := rowMod h m hp
    rw [hOeq, cut, sum_filter, hW0] at e
    simpa only [expand] using e
  have i0 : (i : ZMod m) ≠ 0 := cast_ne_zero hi
  -- the four partners all have residue `-i`
  have ea : (a : ZMod m) = -i := by
    have e := col (x i) (by omega)
    have mb : x i ∉ seg x b := by seg_out
    have mc : x i ∉ seg x c := by seg_out
    have md : x i ∉ seg x d := by seg_out
    have mi : x i ∈ seg x i := by seg_in
    rw [ite_eq_left xa, ite_eq_right mb, ite_eq_right mc, ite_eq_right md, ite_eq_left mi] at e
    linear_combination e
  have eb : (b : ZMod m) = -i := by
    have e := col (x i + i - 1) (by omega)
    have ma : x i + i - 1 ∉ seg x a := by seg_out
    have mc : x i + i - 1 ∉ seg x c := by seg_out
    have md : x i + i - 1 ∉ seg x d := by seg_out
    have mi : x i + i - 1 ∈ seg x i := by seg_in
    rw [ite_eq_right ma, ite_eq_left xb, ite_eq_right mc, ite_eq_right md, ite_eq_left mi] at e
    linear_combination e
  have ec : (c : ZMod m) = -i := by
    have e := row (y i) (by omega)
    have ma : y i ∉ seg y a := by seg_out
    have mb : y i ∉ seg y b := by seg_out
    have md : y i ∉ seg y d := by seg_out
    have mi : y i ∈ seg y i := by seg_in
    rw [ite_eq_right ma, ite_eq_right mb, ite_eq_left yc, ite_eq_right md, ite_eq_left mi] at e
    linear_combination e
  have ed : (d : ZMod m) = -i := by
    have e := row (y i + i - 1) (by omega)
    have ma : y i + i - 1 ∉ seg y a := by seg_out
    have mb : y i + i - 1 ∉ seg y b := by seg_out
    have mc : y i + i - 1 ∉ seg y c := by seg_out
    have mi : y i + i - 1 ∈ seg y i := by seg_in
    rw [ite_eq_right ma, ite_eq_right mb, ite_eq_right mc, ite_eq_left yd, ite_eq_left mi] at e
    linear_combination e
  -- the two horizontal partners do not overlap
  have dab : x a + a ≤ x b := by
    by_contra hov
    have e := col (x b) (by omega)
    have ma : x b ∈ seg x a := by seg_in
    have mb : x b ∈ seg x b := by seg_in
    have mc : x b ∉ seg x c := by seg_out
    have md : x b ∉ seg x d := by seg_out
    have mi : x b ∈ seg x i := by seg_in
    rw [ite_eq_left ma, ite_eq_left mb, ite_eq_right mc, ite_eq_right md, ite_eq_left mi] at e
    exact i0 (by linear_combination -e + ea + eb)
  by_cases two : (2 : ZMod m) * i = 0
  · -- then `m = 2` and five odd tiles contradict the area modulo four
    have hall : ∀ j ∈ S, m ∣ 2 * id j := by
      intro j hj
      by_cases hd : m ∣ j
      · exact Dvd.dvd.mul_left hd 2
      · have hjO : j ∈ nonmult m S := mem_filter.mpr ⟨hj, hd⟩
        apply (CharP.cast_eq_zero_iff (ZMod m) m (2 * id j)).mp
        rw [hOeq] at hjO
        simp only [mem_insert, mem_singleton] at hjO
        push_cast
        rcases hjO with rfl | rfl | rfl | rfl | rfl
        · rw [id, ea]; linear_combination -two
        · rw [id, eb]; linear_combination -two
        · rw [id, ec]; linear_combination -two
        · rw [id, ed]; linear_combination -two
        · exact two
    have hd2 : m ∣ 2 := by
      have := Finset.dvd_gcd hall
      rw [Finset.gcd_mul_left, hg] at this
      simpa using this
    have hm2 : m = 2 := by
      have := Nat.le_of_dvd (by norm_num) hd2
      omega
    subst hm2
    have harea := area_mod_four S
    rw [h.area, hcard] at harea
    obtain ⟨w, rfl⟩ := hW
    obtain ⟨v, rfl⟩ := hH
    rw [show 2 * w * (2 * v) = 4 * (w * v) by ring] at harea
    omega
  · -- otherwise the two vertical partners have the same horizontal projection
    have key : ∀ p < W, p ∈ seg x c → p ∈ seg x d := by
      intro p hp hpc
      by_contra hpd
      have hpc' := mem_seg.mp hpc
      have e := col p hp
      have hpi : p ∉ seg x i := by seg_out
      rw [ite_eq_left hpc, ite_eq_right hpd, ite_eq_right hpi] at e
      by_cases hpa : p ∈ seg x a <;> by_cases hpb : p ∈ seg x b
      · have := mem_seg.mp hpa
        have := mem_seg.mp hpb
        omega
      · rw [ite_eq_left hpa, ite_eq_right hpb] at e
        exact two (by linear_combination -e + ea + ec)
      · rw [ite_eq_right hpa, ite_eq_left hpb] at e
        exact two (by linear_combination -e + eb + ec)
      · rw [ite_eq_right hpa, ite_eq_right hpb] at e
        exact i0 (by linear_combination -e + ec)
    have key' : ∀ p < W, p ∈ seg x d → p ∈ seg x c := by
      intro p hp hpd
      by_contra hpc
      have hpd' := mem_seg.mp hpd
      have e := col p hp
      have hpi : p ∉ seg x i := by seg_out
      rw [ite_eq_right hpc, ite_eq_left hpd, ite_eq_right hpi] at e
      by_cases hpa : p ∈ seg x a <;> by_cases hpb : p ∈ seg x b
      · have := mem_seg.mp hpa
        have := mem_seg.mp hpb
        omega
      · rw [ite_eq_left hpa, ite_eq_right hpb] at e
        exact two (by linear_combination -e + ea + ed)
      · rw [ite_eq_right hpa, ite_eq_left hpb] at e
        exact two (by linear_combination -e + eb + ed)
      · rw [ite_eq_right hpa, ite_eq_right hpb] at e
        exact i0 (by linear_combination -e + ed)
    have k1 := mem_seg.mp (key (x c) (by omega) (mem_seg.mpr (by omega)))
    have k2 := mem_seg.mp (key (x c + c - 1) (by omega) (mem_seg.mpr (by omega)))
    have k3 := mem_seg.mp (key' (x d) (by omega) (mem_seg.mpr (by omega)))
    have k4 := mem_seg.mp (key' (x d + d - 1) (by omega) (mem_seg.mpr (by omega)))
    exact hcd (by omega)

end TileGcd
