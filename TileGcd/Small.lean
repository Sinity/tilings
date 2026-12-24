module

public import TileGcd.Basic

@[expose] public section

/-!
# Tiles whose side is not a multiple of a fixed modulus

For any modulus `m ≥ 2`, prime or not, a primitive perfect squared rectangle
has at least three tiles whose side is not a multiple of `m`
(`three_nonmult`). If `m` divides both board sides there are at least five
(`five_nonmult`).
-/

namespace TileGcd
open Finset SquareParity

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- The tiles whose side is not a multiple of `m`. -/
def nonmult (m : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter fun i => ¬ m ∣ i

lemma mem_seg {z : ℕ → ℕ} {i c : ℕ} : c ∈ seg z i ↔ z i ≤ c ∧ c < z i + i := mem_Ico

lemma cast_ne_zero {m i : ℕ} (hi : i ∈ nonmult m S) : (i : ZMod m) ≠ 0 := fun e =>
  (mem_filter.mp hi).2 ((CharP.cast_eq_zero_iff (ZMod m) m i).mp e)

private lemma castSum (m : ℕ) (A : Finset ℕ) :
    ∑ i ∈ A, (i : ZMod m) = ∑ i ∈ A.filter (fun i => ¬ m ∣ i), (i : ZMod m) := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hd
  · exact (CharP.cast_eq_zero_iff (ZMod m) m i).mpr hd
  · rfl

/-- Modulo `m`, the nonmultiples on a unit column sum to the board height. -/
theorem colMod (h : Rect W H S x y) (m : ℕ) {c : ℕ} (hc : c < W) :
    ∑ i ∈ cut (nonmult m S) x c, (i : ZMod m) = (H : ZMod m) := by
  have e : cut (nonmult m S) x c = (cut S x c).filter (fun i => ¬ m ∣ i) := by
    simp only [cut, nonmult, filter_filter]
    exact filter_congr fun i _ => and_comm
  rw [e, ← castSum, ← Nat.cast_sum, colSum h hc]

theorem rowMod (h : Rect W H S x y) (m : ℕ) {q : ℕ} (hq : q < H) :
    ∑ i ∈ cut (nonmult m S) y q, (i : ZMod m) = (W : ZMod m) := colMod h.swap m hq

/-- Modulo `m`, the nonmultiples to the left of a tile on a row through it sum
to its left coordinate. -/
theorem leftMod (h : Rect W H S x y) (m : ℕ) {i q : ℕ} (hi : i ∈ S) (hq : q ∈ seg y i) :
    ∑ j ∈ (cut (nonmult m S) y q).filter (fun j => x j < x i), (j : ZMod m) =
      (x i : ZMod m) := by
  have e : (cut (nonmult m S) y q).filter (fun j => x j < x i) =
      ((cut S y q).filter (fun j => x j < x i)).filter (fun i => ¬ m ∣ i) := by
    simp only [cut, nonmult, filter_filter]
    exact filter_congr fun i _ => by tauto
  rw [e, ← castSum, ← Nat.cast_sum, leftSum h hi hq]

theorem belowMod (h : Rect W H S x y) (m : ℕ) {i c : ℕ} (hi : i ∈ S) (hc : c ∈ seg x i) :
    ∑ j ∈ (cut (nonmult m S) x c).filter (fun j => y j < y i), (j : ZMod m) =
      (y i : ZMod m) := leftMod h.swap m hi hc

/-- A unit column and a unit row share at most one tile. -/
lemma meet (h : Rect W H S x y) {O : Finset ℕ} (hO : O ⊆ S) (p q : ℕ) :
    ((cut O x p) ∩ (cut O y q)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  simp only [mem_inter, cut, mem_filter, mem_seg] at hi hj
  by_contra ne
  have := h.apart i (hO hi.1.1) j (hO hj.1.1) ne
  omega

lemma nonmult_nonempty (hg : S.gcd id = 1) {m : ℕ} (hm : 2 ≤ m) :
    (nonmult m S).Nonempty := by
  by_contra hne
  have hd : m ∣ S.gcd id := Finset.dvd_gcd fun i hi => by
    by_contra hni
    exact hne ⟨i, mem_filter.mpr ⟨hi, hni⟩⟩
  rw [hg] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

/-! ## Five nonmultiples when the modulus divides both board sides -/

lemma partner {O : Finset ℕ} {z : ℕ → ℕ} {i p : ℕ}
    (hi : i ∈ cut O z p) (hs : cut O z p ≠ {i}) : ∃ j ∈ cut O z p, j ≠ i := by
  by_contra! hcon
  exact hs (by
    ext j
    rw [mem_singleton]
    exact ⟨hcon j, fun e => e.symm ▸ hi⟩)

/-- Partners at the two ends of the largest tile differ since both are shorter. -/
private lemma endpoints {n i : ℕ} {O : Finset ℕ} {z : ℕ → ℕ}
    (hi : i ∈ O) (hp : 0 < i) (hf : z i + i ≤ n) (hm : ∀ j ∈ O, j ≤ i)
    (hs : ∀ p < n, ∀ j, cut O z p ≠ {j}) :
    ∃ a ∈ O, ∃ b ∈ O, a ≠ b ∧ a ≠ i ∧ b ≠ i ∧
      (∃ p, i ∈ cut O z p ∧ a ∈ cut O z p) ∧
      (∃ p, i ∈ cut O z p ∧ b ∈ cut O z p) := by
  have hl : i ∈ cut O z (z i) := mem_filter.mpr ⟨hi, mem_Ico.mpr (by omega)⟩
  have hr : i ∈ cut O z (z i + i - 1) := mem_filter.mpr ⟨hi, mem_Ico.mpr (by omega)⟩
  obtain ⟨a, ha, hai⟩ := partner hl (hs _ (by omega) i)
  obtain ⟨b, hb, hbi⟩ := partner hr (hs _ (by omega) i)
  refine ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1, ?_, hai, hbi,
    ⟨_, hl, ha⟩, ⟨_, hr, hb⟩⟩
  rintro rfl
  have h₁ := mem_Ico.mp (mem_filter.mp ha).2
  have h₂ := mem_Ico.mp (mem_filter.mp hb).2
  have := hm a (mem_filter.mp ha).1
  omega

/-- If no unit column or row meets exactly one tile of a nonempty family, the
family has at least five tiles. -/
theorem five_of_noSingleton {O : Finset ℕ} (ho : O.Nonempty)
    (fits : ∀ i ∈ O, 0 < i ∧ x i + i ≤ W ∧ y i + i ≤ H)
    (hmeet : ∀ p q, ((cut O x p) ∩ (cut O y q)).card ≤ 1)
    (hx : ∀ p < W, ∀ j, cut O x p ≠ {j}) (hy : ∀ p < H, ∀ j, cut O y p ≠ {j}) :
    5 ≤ O.card := by
  let i := O.max' ho
  have hi : i ∈ O := max'_mem O ho
  have hm : ∀ j ∈ O, j ≤ i := fun j hj => le_max' O j hj
  obtain ⟨hp, hxi, hyi⟩ := fits i hi
  obtain ⟨a, ha, b, hb, hab, hai, hbi, hl, hr⟩ := endpoints (z := x) hi hp hxi hm hx
  obtain ⟨c, hc, d, hd, hcd, hci, hdi, ht, hu⟩ := endpoints (z := y) hi hp hyi hm hy
  have separate {j k : ℕ} (hj : j ≠ i)
      (hjx : ∃ p, i ∈ cut O x p ∧ j ∈ cut O x p)
      (hky : ∃ q, i ∈ cut O y q ∧ k ∈ cut O y q) : j ≠ k := by
    rintro rfl
    obtain ⟨p, hip, hjp⟩ := hjx
    obtain ⟨q, hiq, hjq⟩ := hky
    exact hj (card_le_one.mp (hmeet p q) _ (mem_inter.mpr ⟨hjp, hjq⟩)
      _ (mem_inter.mpr ⟨hip, hiq⟩))
  have sub : ({a,b,c,d,i} : Finset ℕ) ⊆ O := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> assumption
  have eq : ({a,b,c,d,i} : Finset ℕ).card = 5 := by
    simp [hab, hai, hbi, hcd, hci, hdi, separate hai hl ht, separate hai hl hu,
      separate hbi hr ht, separate hbi hr hu]
  exact eq ▸ card_le_card sub

/-- If `m ≥ 2` divides both sides of a primitive perfect squared rectangle, at
least five tiles have sides that are not multiples of `m`. -/
theorem five_nonmult (h : Rect W H S x y) (hg : S.gcd id = 1) {m : ℕ} (hm : 2 ≤ m)
    (hW : m ∣ W) (hH : m ∣ H) : 5 ≤ (nonmult m S).card := by
  have sub : nonmult m S ⊆ S := filter_subset _ _
  refine five_of_noSingleton (nonmult_nonempty hg hm) (fun i hi => h.fits i (sub hi))
    (meet h sub) ?_ ?_
  · intro p hp j e
    have hj : j ∈ cut (nonmult m S) x p := by
      rw [e]
      exact mem_singleton_self j
    have hs := colMod h m hp
    rw [e, sum_singleton, (CharP.cast_eq_zero_iff (ZMod m) m H).mpr hH] at hs
    exact cast_ne_zero (mem_filter.mp hj).1 hs
  · intro p hp j e
    have hj : j ∈ cut (nonmult m S) y p := by
      rw [e]
      exact mem_singleton_self j
    have hs := rowMod h m hp
    rw [e, sum_singleton, (CharP.cast_eq_zero_iff (ZMod m) m W).mpr hW] at hs
    exact cast_ne_zero (mem_filter.mp hj).1 hs

/-! ## Three nonmultiples in every rectangle -/

private lemma one_absurd (h : Rect W H S x y) {m a : ℕ} (hE : nonmult m S = {a}) :
    False := by
  have haE : a ∈ nonmult m S := by
    rw [hE]
    exact mem_singleton_self a
  have haS : a ∈ S := (mem_filter.mp haE).1
  have ha0 := cast_ne_zero haE
  obtain ⟨apos, ax, ay⟩ := h.fits a haS
  have keyx : ∀ c < W, c ∈ seg x a := by
    intro c hc
    by_contra hout
    have e1 := colMod h m hc
    have e2 := colMod h m (c := x a) (by omega)
    rw [hE, cut, sum_filter, sum_singleton] at e1 e2
    rw [ite_eq_right hout] at e1
    rw [ite_eq_left (mem_seg.mpr ⟨le_rfl, by omega⟩)] at e2
    exact ha0 (e2.trans e1.symm)
  have keyy : ∀ c < H, c ∈ seg y a := by
    intro c hc
    by_contra hout
    have e1 := rowMod h m hc
    have e2 := rowMod h m (q := y a) (by omega)
    rw [hE, cut, sum_filter, sum_singleton] at e1 e2
    rw [ite_eq_right hout] at e1
    rw [ite_eq_left (mem_seg.mpr ⟨le_rfl, by omega⟩)] at e2
    exact ha0 (e2.trans e1.symm)
  have hW := h.posW
  have hH := h.posH
  have x0 := mem_seg.mp (keyx 0 hW)
  have x1 := mem_seg.mp (keyx (W - 1) (by omega))
  have y0 := mem_seg.mp (keyy 0 hH)
  have y1 := mem_seg.mp (keyy (H - 1) (by omega))
  obtain ⟨j, hj, hja⟩ := exists_mem_ne (by have := h.nontrivial; omega : 1 < S.card) a
  have fj := h.fits j hj
  have sep := h.apart a haS j hj (Ne.symm hja)
  omega

/-- Two tiles whose weights give a constant sum along an axis split it in two. -/
private lemma axis2 {m n a b : ℕ} {z : ℕ → ℕ} {L : ZMod m} (hab : a ≠ b)
    (ha0 : (a : ZMod m) ≠ 0) (hb0 : (b : ZMod m) ≠ 0) (apos : 0 < a) (bpos : 0 < b)
    (af : z a + a ≤ n) (bf : z b + b ≤ n)
    (key : ∀ c < n, (if c ∈ seg z a then (a : ZMod m) else 0) +
      (if c ∈ seg z b then (b : ZMod m) else 0) = L) :
    (z a = 0 ∧ z a + a = z b ∧ z b + b = n) ∨ (z b = 0 ∧ z b + b = z a ∧ z a + a = n) := by
  have nsa : ∀ c < n, ∀ c' < n, c ∈ seg z a → c' ∉ seg z a →
      ¬ (c ∈ seg z b ↔ c' ∈ seg z b) := by
    intro c hc c' hc' h1 h2 hiff
    have e1 := key c hc
    have e2 := key c' hc'
    rw [ite_eq_left h1] at e1
    rw [ite_eq_right h2] at e2
    by_cases hb : c ∈ seg z b
    · rw [ite_eq_left hb] at e1
      rw [ite_eq_left (hiff.mp hb)] at e2
      exact ha0 (by linear_combination e1 - e2)
    · rw [ite_eq_right hb] at e1
      rw [ite_eq_right (fun h => hb (hiff.mpr h))] at e2
      exact ha0 (by linear_combination e1 - e2)
  have nsb : ∀ c < n, ∀ c' < n, c ∈ seg z b → c' ∉ seg z b →
      ¬ (c ∈ seg z a ↔ c' ∈ seg z a) := by
    intro c hc c' hc' h1 h2 hiff
    have e1 := key c hc
    have e2 := key c' hc'
    rw [ite_eq_left h1] at e1
    rw [ite_eq_right h2] at e2
    by_cases ha : c ∈ seg z a
    · rw [ite_eq_left ha] at e1
      rw [ite_eq_left (hiff.mp ha)] at e2
      exact hb0 (by linear_combination e1 - e2)
    · rw [ite_eq_right ha] at e1
      rw [ite_eq_right (fun h => ha (hiff.mpr h))] at e2
      exact hb0 (by linear_combination e1 - e2)
  have P1 : 0 < z a → (z b + b = z a ∨ z b = z a) := by
    intro hpos
    have := nsa (z a) (by omega) (z a - 1) (by omega) (mem_seg.mpr ⟨le_rfl, by omega⟩)
      (fun hin => by have := mem_seg.mp hin; omega)
    simp only [mem_seg] at this
    omega
  have P2 : z a + a < n → (z b + b = z a + a ∨ z b = z a + a) := by
    intro hlt
    have := nsa (z a + a - 1) (by omega) (z a + a) hlt (mem_seg.mpr (by omega))
      (fun hin => by have := mem_seg.mp hin; omega)
    simp only [mem_seg] at this
    omega
  have P3 : 0 < z b → (z a + a = z b ∨ z a = z b) := by
    intro hpos
    have := nsb (z b) (by omega) (z b - 1) (by omega) (mem_seg.mpr ⟨le_rfl, by omega⟩)
      (fun hin => by have := mem_seg.mp hin; omega)
    simp only [mem_seg] at this
    omega
  have P4 : z b + b < n → (z a + a = z b + b ∨ z a = z b + b) := by
    intro hlt
    have := nsb (z b + b - 1) (by omega) (z b + b) hlt (mem_seg.mpr (by omega))
      (fun hin => by have := mem_seg.mp hin; omega)
    simp only [mem_seg] at this
    omega
  omega

private lemma two_absurd (h : Rect W H S x y) {m a b : ℕ} (hab : a ≠ b)
    (hE : nonmult m S = {a, b}) : False := by
  have haE : a ∈ nonmult m S := by
    rw [hE]
    simp
  have hbE : b ∈ nonmult m S := by
    rw [hE]
    simp
  have haS : a ∈ S := (mem_filter.mp haE).1
  have hbS : b ∈ S := (mem_filter.mp hbE).1
  have ha0 := cast_ne_zero haE
  have hb0 := cast_ne_zero hbE
  obtain ⟨apos, ax, ay⟩ := h.fits a haS
  obtain ⟨bpos, bx, bY⟩ := h.fits b hbS
  have sx := axis2 (z := x) hab ha0 hb0 apos bpos ax bx (fun c hc => by
    have := colMod h m hc
    rwa [hE, cut, sum_filter, sum_pair hab] at this)
  have sy := axis2 (z := y) hab ha0 hb0 apos bpos ay bY (fun c hc => by
    have := rowMod h m hc
    rwa [hE, cut, sum_filter, sum_pair hab] at this)
  rcases sx with ⟨xa0, xab, xbW⟩ | ⟨xb0, xba, xaW⟩
  · have hrow := leftMod h m hbS (mem_seg.mpr ⟨le_rfl, by omega⟩ : y b ∈ seg y b)
    have hempty : (cut (nonmult m S) y (y b)).filter (fun j => x j < x b) = ∅ := by
      rw [hE]
      apply eq_empty_of_forall_notMem
      intro j hj
      simp only [cut, mem_filter, mem_insert, mem_singleton, mem_seg] at hj
      obtain ⟨⟨rfl | rfl, hin⟩, hlt⟩ := hj <;> omega
    rw [hempty, sum_empty] at hrow
    have e : x b = a := by omega
    rw [e] at hrow
    exact ha0 hrow.symm
  · have hrow := leftMod h m haS (mem_seg.mpr ⟨le_rfl, by omega⟩ : y a ∈ seg y a)
    have hempty : (cut (nonmult m S) y (y a)).filter (fun j => x j < x a) = ∅ := by
      rw [hE]
      apply eq_empty_of_forall_notMem
      intro j hj
      simp only [cut, mem_filter, mem_insert, mem_singleton, mem_seg] at hj
      obtain ⟨⟨rfl | rfl, hin⟩, hlt⟩ := hj <;> omega
    rw [hempty, sum_empty] at hrow
    have e : x a = b := by omega
    rw [e] at hrow
    exact hb0 hrow.symm

/-- In a primitive perfect squared rectangle, for every modulus `m ≥ 2` at
least three tiles have sides that are not multiples of `m`. -/
theorem three_nonmult (h : Rect W H S x y) (hg : S.gcd id = 1) {m : ℕ} (hm : 2 ≤ m) :
    3 ≤ (nonmult m S).card := by
  have hpos := card_pos.mpr (nonmult_nonempty hg hm)
  by_contra hlt
  have hcard : (nonmult m S).card = 1 ∨ (nonmult m S).card = 2 := by omega
  rcases hcard with h1 | h2
  · obtain ⟨a, hE⟩ := card_eq_one.mp h1
    exact one_absurd h hE
  · obtain ⟨a, b, hab, hE⟩ := card_eq_two.mp h2
    exact two_absurd h hab hE

end TileGcd
