module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Odd tiles in a perfect squared square

The board and all tiles are axis-parallel squares on the integer grid.
The side lengths are distinct and have greatest common divisor one.
The lower bound applies to both simple and compound tilings.
The two examples come from published tables. See the README for sources.
-/

namespace SquareParity
open Finset

/-- The subset of the tile sizes that are odd. -/
def odds (S : Finset ℕ) : Finset ℕ := S.filter fun i => i % 2 = 1

/-- A nontrivial perfect tiling of an n by n board. Indexing by the finite set
of side lengths S enforces distinctness. The lower left corner of tile i is
(x i, y i). Positive contained squares have disjoint interiors and total area
equal to the board area, so cover the board. -/
def Tiling (n : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ) : Prop :=
  0 < n ∧ 2 ≤ S.card ∧
  (∀ i ∈ S, 0 < i ∧ x i + i ≤ n ∧ y i + i ≤ n) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i) ∧
  (∑ i ∈ S, i ^ 2) = n ^ 2

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## From the tiling to alternating sums -/

def seg (z : ℕ → ℕ) (i : ℕ) : Finset ℕ := Ico (z i) (z i + i)
def cut (S : Finset ℕ) (z : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  S.filter fun i => p ∈ seg z i
def alt (p : ℕ) : ℤ := if p % 2 = 0 then 1 else -1

def triple (n : ℕ) (O : Finset ℕ) (z : ℕ → ℕ) : Finset ℕ :=
  (range n).filter fun p => 3 ≤ (cut O z p).card

structure Strips (n : ℕ) (O : Finset ℕ) (x y : ℕ → ℕ) : Prop where
  positive : 0 < n
  fits : ∀ i ∈ O, 0 < i ∧ i < n ∧ x i + i ≤ n ∧ y i + i ≤ n
  meet : ∀ p q, ((cut O x p) ∩ (cut O y q)).card ≤ 1
  horiz : ∀ p < n, (∑ i ∈ cut O x p, alt (y i)) = (↑(n % 2) : ℤ)
  vert : ∀ p < n, (∑ i ∈ cut O y p, alt (x i)) = (↑(n % 2) : ℤ)
  board : (∑ i ∈ O, alt (x i) * alt (y i)) = (↑(n % 2) : ℤ)

end SquareParity
namespace SquareParity
open Finset

variable {n : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

private theorem Tiling.fits (h : Tiling n S x y) (i) (hi : i ∈ S) :
    0 < i ∧ x i + i ≤ n ∧ y i + i ≤ n := h.2.2.1 i hi

private theorem Tiling.apart (h : Tiling n S x y) (i) (hi : i ∈ S) (j) (hj : j ∈ S)
    (ne : i ≠ j) :
    x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i :=
  h.2.2.2.1 i hi j hj ne

private theorem Tiling.area (h : Tiling n S x y) :
    (∑ i ∈ S, i ^ 2) = n ^ 2 := h.2.2.2.2

private def cells (x y : ℕ → ℕ) (i : ℕ) := seg x i ×ˢ seg y i

private lemma cells_disjoint (h : Tiling n S x y) :
    (S : Set ℕ).PairwiseDisjoint (cells x y) := by
  intro i hi j hj ne
  have sep := h.apart i hi j hj ne
  apply Finset.disjoint_left.mpr
  rintro ⟨p,q⟩ a b
  simp only [cells,mem_product,seg,mem_Ico] at a b
  omega

private lemma cover_cells (h : Tiling n S x y) :
    S.biUnion (cells x y) = range n ×ˢ range n := by
  apply eq_of_subset_of_card_le
  · rintro ⟨p,q⟩ hp
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hp
    have fit := h.fits i hi
    simp only [cells,mem_product,seg,mem_Ico] at e
    simp only [mem_product,mem_range]
    omega
  rw [card_biUnion (cells_disjoint h),card_product,card_range,← sq,← h.area]
  exact sum_le_sum fun i _ => by simp [cells,seg,card_product,Nat.card_Ico,sq]

/-- For a separable weight, sum over the whole board or first over each tile. -/
private lemma weighted (h : Tiling n S x y) (f g : ℕ → ℤ) :
    (∑ i ∈ S, (∑ p ∈ seg x i, f p) * (∑ q ∈ seg y i, g q)) =
      (∑ p ∈ range n, f p) * (∑ q ∈ range n, g q) := by
  have prod (A B : Finset ℕ) :
      (∑ u ∈ A ×ˢ B, f u.1 * g u.2) = (∑ p ∈ A, f p) * (∑ q ∈ B, g q) := by
    rw [sum_product,sum_mul]
    simp only [mul_sum]
  have eq := congrArg (fun C : Finset (ℕ × ℕ) => ∑ u ∈ C, f u.1 * g u.2) (cover_cells h)
  rw [sum_biUnion (cells_disjoint h)] at eq
  simpa only [cells,prod] using eq

private lemma alt_interval (a i : ℕ) :
    ∑ p ∈ Ico a (a+i), alt p = if i % 2 = 1 then alt a else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_succ,sum_Ico_succ_top (Nat.le_add_right a i),ih]
    unfold alt
    split_ifs <;> omega

private lemma alt_board (n : ℕ) : ∑ p ∈ range n, alt p = (↑(n % 2) : ℤ) := by
  have e := alt_interval 0 n
  rw [zero_add,← range_eq_Ico] at e
  rw [e]
  simp only [alt]
  split_ifs <;> omega

theorem toStrips (h : Tiling n S x y) : Strips n (odds S) x y := by
  refine ⟨h.1,?_,?_,?_,?_,?_⟩
  · intro i hi
    have si := (mem_filter.mp hi).1
    obtain ⟨pi,xi,yi⟩ := h.fits i si
    refine ⟨pi,?_,xi,yi⟩
    have hne : (S.erase i).Nonempty := by
      rw [← card_pos,card_erase_of_mem si]
      have := h.2.1
      omega
    obtain ⟨j,hj⟩ := hne
    obtain ⟨ne,sj⟩ := mem_erase.mp hj
    have fit := h.fits j sj
    have sep := h.apart j sj i si ne
    omega
  · intro p q
    apply card_le_one.mpr
    intro i hi j hj
    simp only [mem_inter,cut,odds,mem_filter] at hi hj
    by_contra ne
    exact Finset.disjoint_left.mp (cells_disjoint h hi.1.1.1 hj.1.1.1 ne)
      (show (p,q) ∈ cells x y i from mem_product.mpr ⟨hi.1.2,hi.2.2⟩)
      (mem_product.mpr ⟨hj.1.2,hj.2.2⟩)
  · intro p hp
    have eq := weighted h (fun t => if t = p then 1 else 0) alt
    simp only [sum_ite_eq',alt_board,mem_range,hp,ite_true,one_mul] at eq
    rw [← eq]
    unfold cut odds
    rw [sum_filter,sum_filter]
    simp only [seg,alt_interval]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  · intro p hp
    have eq := weighted h alt (fun t => if t = p then 1 else 0)
    simp only [sum_ite_eq',alt_board,mem_range,hp,ite_true,mul_one] at eq
    rw [← eq]
    unfold cut odds
    rw [sum_filter,sum_filter]
    simp only [seg,alt_interval]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  · have eq := weighted h alt alt
    rw [alt_board] at eq
    have sqmod : (↑(n % 2) : ℤ) * ↑(n % 2) = ↑(n % 2) := by
      rcases Nat.mod_two_eq_zero_or_one n with hz | hz <;> simp [hz]
    rw [sqmod] at eq
    rw [← eq]
    simp only [odds,sum_filter,seg,alt_interval]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp

end SquareParity
namespace SquareParity
open Finset

/-! ## Five odd tiles would give equally many triple rows and columns -/

private lemma equal_cut_total {n : ℕ} {O : Finset ℕ} {z : ℕ → ℕ}
    (hf : ∀ i ∈ O, z i + i ≤ n) :
    (∑ p ∈ range n, (cut O z p).card) = ∑ i ∈ O, i := by
  simp only [cut, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have he : (range n).filter (fun p => p ∈ seg z i) = seg z i := by
    ext p
    rw [mem_filter, mem_range, and_iff_right_of_imp]
    exact fun hp => (mem_Ico.mp hp).2.trans_le (hf i hi)
  rw [← sum_filter, he]
  simp [seg]

private lemma equal_cut_odd {C : Finset ℕ} {z : ℕ → ℕ}
    (h : (∑ i ∈ C, alt (z i)) = 1) : C.card % 2 = 1 := by
  have he (i : ℕ) : alt (z i) = 1 - 2 * (if z i % 2 = 0 then 0 else 1 : ℤ) := by
    unfold alt
    split <;> norm_num
  simp only [he, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at h
  omega

private lemma equal_cut_classify {n : ℕ} {O : Finset ℕ} {z w : ℕ → ℕ}
    (hc : O.card = 5)
    (ht : (∑ p ∈ range n, (cut O z p).card) = ∑ p ∈ range n, (cut O w p).card)
    (hm : ∀ p q, ((cut O z p) ∩ (cut O w q)).card ≤ 1)
    (hs : ∀ p < n, (∑ i ∈ cut O z p, alt (w i)) = 1)
    (p : ℕ) (hp : p < n) : (cut O z p).card = 1 ∨ (cut O z p).card = 3 := by
  have hodd := equal_cut_odd (hs p hp)
  by_contra h
  have he : cut O z p = O := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hw (q : ℕ) : (cut O w q).card ≤ 1 := by
    have hq := hm p q
    rw [he, inter_eq_right.mpr (show cut O w q ⊆ O from filter_subset _ _)] at hq
    exact hq
  apply (ne_of_lt (show (∑ q ∈ range n, (cut O w q).card) <
      ∑ q ∈ range n, (cut O z q).card from ?_)) ht.symm
  apply sum_lt_sum
  · intro q hq
    have := equal_cut_odd (hs q (mem_range.mp hq))
    have := hw q
    omega
  · refine ⟨p, mem_range.mpr hp, ?_⟩
    rw [he, hc]
    exact (hw p).trans_lt (by decide)

private lemma equal_cut_sum {n : ℕ} {O : Finset ℕ} {z : ℕ → ℕ}
    (h : ∀ p < n, (cut O z p).card = 1 ∨ (cut O z p).card = 3) :
    (∑ p ∈ range n, (cut O z p).card) = n + 2 * (triple n O z).card := by
  have he : (∑ p ∈ range n, (cut O z p).card) =
      ∑ p ∈ range n, (1 + 2 * (if 3 ≤ (cut O z p).card then 1 else 0 : ℕ)) := by
    refine sum_congr rfl fun p hp => ?_
    rcases h p (mem_range.mp hp) with h1 | h3 <;> simp [*]
  rw [he, sum_add_distrib, ← mul_sum, ← sum_filter]
  simp [triple]

theorem tripleEqual {n : ℕ} {O : Finset ℕ} {x y : ℕ → ℕ} (h : Strips n O x y)
    (ho : n % 2 = 1) (hc : O.card = 5) :
    (triple n O x).card = (triple n O y).card := by
  have ht : (∑ p ∈ range n, (cut O x p).card) = ∑ p ∈ range n, (cut O y p).card :=
    (equal_cut_total (fun i hi => (h.fits i hi).2.2.1)).trans
      (equal_cut_total (fun i hi => (h.fits i hi).2.2.2)).symm
  have hx := equal_cut_classify hc ht h.meet (by simpa [ho] using h.horiz)
  have hy := equal_cut_classify hc ht.symm (fun p q => by rw [inter_comm]; exact h.meet q p)
    (by simpa [ho] using h.vert)
  rw [equal_cut_sum hx, equal_cut_sum hy] at ht
  omega

end SquareParity

namespace SquareParity
open Finset

/-- With five tiles, every pair of perpendicular cuts meeting at least three
tiles each covers the whole family. Hence every tile projects onto all
such cuts in at least one direction. -/
theorem fiveLarge {n : ℕ} {O : Finset ℕ} {x y : ℕ → ℕ}
    (h : Strips n O x y) (hc : O.card = 5)
    (hs : (triple n O x).card = (triple n O y).card)
    (i : ℕ) (hi : i ∈ O) : (triple n O x).card ≤ i := by
  have bound (z : ℕ → ℕ) (hz : triple n O z ⊆ seg z i) :
      (triple n O z).card ≤ i := by
    simpa [seg] using card_le_card hz
  by_cases hx : triple n O x ⊆ seg x i
  · exact bound x hx
  obtain ⟨p, hp, hmiss⟩ := Finset.not_subset.mp hx
  rw [hs]
  apply bound y
  intro q hq
  have hcover : cut O x p ∪ cut O y q = O := by
    apply eq_of_subset_of_card_le
    · exact union_subset (filter_subset _ _) (filter_subset _ _)
    · have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      have hm := h.meet p q
      have hu := card_union_add_card_inter (cut O x p) (cut O y q)
      omega
  have hmem := mem_union.mp (hcover.symm ▸ hi : i ∈ cut O x p ∪ cut O y q)
  exact (mem_filter.mp (hmem.resolve_left (fun hp => hmiss (mem_filter.mp hp).2))).2

end SquareParity
namespace SquareParity
open Finset

/-! ## Even side. Find four distinct neighbours of the largest odd square -/

private lemma evenPartner {O : Finset ℕ} {z w : ℕ → ℕ} {i p : ℕ}
    (hi : i ∈ cut O z p) (hs : (∑ j ∈ cut O z p, alt (w j)) = 0) :
    ∃ j ∈ cut O z p, j ≠ i := by
  by_contra! h
  have eq : cut O z p = {i} := by
    ext j
    rw [mem_singleton]
    exact ⟨h j, fun e => e.symm ▸ hi⟩
  rw [eq, sum_singleton] at hs
  unfold alt at hs
  split at hs <;> norm_num at hs

/-- Partners at the two endpoints must differ since both are shorter. -/
private lemma evenEndpoints {n i : ℕ} {O : Finset ℕ} {z w : ℕ → ℕ}
    (hi : i ∈ O) (hp : 0 < i) (hf : z i + i ≤ n) (hm : ∀ j ∈ O, j ≤ i)
    (hs : ∀ p < n, (∑ j ∈ cut O z p, alt (w j)) = 0) :
    ∃ a ∈ O, ∃ b ∈ O, a ≠ b ∧ a ≠ i ∧ b ≠ i ∧
      (∃ p, i ∈ cut O z p ∧ a ∈ cut O z p) ∧
      (∃ p, i ∈ cut O z p ∧ b ∈ cut O z p) := by
  have hl : i ∈ cut O z (z i) := mem_filter.mpr ⟨hi, mem_Ico.mpr (by omega)⟩
  have hr : i ∈ cut O z (z i + i - 1) := mem_filter.mpr ⟨hi, mem_Ico.mpr (by omega)⟩
  obtain ⟨a, ha, hai⟩ := evenPartner hl (hs _ (by omega))
  obtain ⟨b, hb, hbi⟩ := evenPartner hr (hs _ (by omega))
  refine ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1, ?_, hai, hbi,
    ⟨_, hl, ha⟩, ⟨_, hr, hb⟩⟩
  rintro rfl
  have h₁ := mem_Ico.mp (mem_filter.mp ha).2
  have h₂ := mem_Ico.mp (mem_filter.mp hb).2
  have := hm a (mem_filter.mp ha).1
  omega

theorem evenFive {n : ℕ} {O : Finset ℕ} {x y : ℕ → ℕ} (h : Strips n O x y)
    (he : n % 2 = 0) (ho : O.Nonempty) : 5 ≤ O.card := by
  let i := O.max' ho
  have hi : i ∈ O := max'_mem O ho
  have hm : ∀ j ∈ O, j ≤ i := fun j hj => le_max' O j hj
  obtain ⟨hp, _, hx, hy⟩ := h.fits i hi
  obtain ⟨a, ha, b, hb, hab, hai, hbi, hl, hr⟩ :=
    evenEndpoints (w := y) hi hp hx hm (fun p hp' => by simpa [he] using h.horiz p hp')
  obtain ⟨c, hc, d, hd, hcd, hci, hdi, ht, hu⟩ :=
    evenEndpoints (w := x) hi hp hy hm (fun p hp' => by simpa [he] using h.vert p hp')
  have separate {j k : ℕ} (hj : j ≠ i)
      (hjx : ∃ p, i ∈ cut O x p ∧ j ∈ cut O x p)
      (hky : ∃ q, i ∈ cut O y q ∧ k ∈ cut O y q) : j ≠ k := by
    rintro rfl
    obtain ⟨p, hip, hjp⟩ := hjx
    obtain ⟨q, hiq, hjq⟩ := hky
    exact hj (card_le_one.mp (h.meet p q) _ (mem_inter.mpr ⟨hjp, hjq⟩)
      _ (mem_inter.mpr ⟨hip, hiq⟩))
  have sub : ({a,b,c,d,i} : Finset ℕ) ⊆ O := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> assumption
  have eq : ({a,b,c,d,i} : Finset ℕ).card = 5 := by
    simp [hab, hai, hbi, hcd, hci, hdi, separate hai hl ht, separate hai hl hu,
      separate hbi hr ht, separate hbi hr hu]
  exact eq ▸ card_le_card sub

end SquareParity
namespace SquareParity
open Finset
set_option maxHeartbeats 800000

/-! ## Odd side. The two negative tiles would have equal size -/

private lemma alternatingCount (s : Finset ℕ) (f : ℕ → ℤ)
    (hf : ∀ j, f j = 1 ∨ f j = -1) :
    ∑ j ∈ s, f j = (s.card : ℤ) - 2 * (s.filter fun j => f j = -1).card := by
  calc
    _ = ∑ j ∈ s, ((1 : ℤ) - 2 * (if f j = -1 then (1 : ℤ) else 0)) := by
      apply sum_congr rfl
      intro j _
      rcases hf j with h | h <;> norm_num [h]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
      simp

private lemma altSigns (p : ℕ) : alt p = 1 ∨ alt p = -1 := by
  unfold alt
  split <;> simp

/-- An odd starting coordinate forces every cut through the tile in the other
direction to meet at least three odd squares. -/
private lemma negativeSpan {n i : ℕ} {O : Finset ℕ} {x y : ℕ → ℕ}
    (hi : i ∈ O) (hfit : x i + i ≤ n) (hneg : alt (y i) = -1)
    (hs : ∀ p < n, ∑ j ∈ cut O x p, alt (y j) = (1 : ℤ)) :
    i ≤ (triple n O x).card := by
  have sub : seg x i ⊆ triple n O x := by
    intro p hp
    have hp' := mem_Ico.mp hp
    have hpN : p < n := by omega
    apply mem_filter.mpr
    refine ⟨mem_range.mpr hpN, ?_⟩
    have hpos : 0 < ((cut O x p).filter fun j => alt (y j) = -1).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hp⟩, hneg⟩⟩
    have hcount := alternatingCount (cut O x p) (fun j => alt (y j))
      (fun j => altSigns (y j))
    have ht := hs p hpN
    omega
  simpa [seg] using card_le_card sub

private lemma notOne {n : ℕ} {O : Finset ℕ} {x y : ℕ → ℕ}
    (h : Strips n O x y) (ho : n % 2 = 1) : O.card ≠ 1 := by
  intro h1
  obtain ⟨i, rfl⟩ := card_eq_one.mp h1
  have sub : range n ⊆ seg x i := by
    intro p hp
    by_contra hn
    have hz := h.horiz p (mem_range.mp hp)
    have hzero : cut {i} x p = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨ha, hb⟩ := mem_filter.mp hj
      rw [mem_singleton] at ha
      exact hn (ha ▸ hb)
    simp [hzero, ho] at hz
  have hi := (h.fits i (by simp)).2.1
  have hc : n ≤ i := by simpa [seg] using card_le_card sub
  exact hi.not_ge hc

/-- The chessboard sum requires exactly two negative contributions from five
odd squares. Each such square would have to have exactly the same side. -/
theorem notFive {n : ℕ} {O : Finset ℕ} {x y : ℕ → ℕ}
    (h : Strips n O x y) (ho : n % 2 = 1) (hc : O.card = 5)
    (hs : (triple n O x).card = (triple n O y).card)
    (hl : ∀ i ∈ O, (triple n O x).card ≤ i) : False := by
  let neg := O.filter fun j => alt (x j) * alt (y j) = -1
  have hn : neg.card = 2 := by
    have hh := alternatingCount O (fun j => alt (x j) * alt (y j)) (by
      intro j
      rcases altSigns (x j) with hu|hu <;> rcases altSigns (y j) with hv|hv <;>
        norm_num [hu, hv])
    change (∑ j ∈ O, alt (x j) * alt (y j)) = (O.card : ℤ) - 2 * neg.card at hh
    rw [h.board, ho, hc] at hh
    omega
  have sub : neg ⊆ {(triple n O x).card} := by
    intro i hi
    obtain ⟨hm, hn'⟩ := mem_filter.mp hi
    rw [mem_singleton]
    apply le_antisymm _ (hl i hm)
    rcases altSigns (x i) with h1|h1
    · have h2 : alt (y i) = -1 := by simpa [h1] using hn'
      exact negativeSpan hm (h.fits i hm).2.2.1 h2 (by simpa [ho] using h.horiz)
    · rw [hs]
      exact negativeSpan hm (h.fits i hm).2.2.2 h1 (by simpa [ho] using h.vert)
  have small := card_le_card sub
  rw [card_singleton, hn] at small
  omega

end SquareParity
namespace SquareParity
open Finset

/-! ## The area congruence and the sharp lower bound -/

private lemma squareMod (n : ℕ) : n^2 % 4 = n % 2 := by
  by_cases he : n % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
    rw [hk, show (2*k)^2 = 4*k^2 by ring]
    omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by omega⟩
    rw [hk, show (2*k+1)^2 = 4*(k^2+k)+1 by ring]
    omega

private lemma oddsMod (S : Finset ℕ) :
    (∑ i ∈ S, i^2) % 4 = (odds S).card % 4 := by
  unfold odds
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, Nat.add_mod, ih, squareMod, filter_insert]
    split
    · rw [card_insert_of_notMem (by simp [hi])]
      omega
    · omega

private lemma oddExists (S : Finset ℕ) (hg : S.gcd id = 1) :
    (odds S).Nonempty := by
  by_contra h
  have hd : 2 ∣ S.gcd id := by
    apply Finset.dvd_gcd
    intro i hi
    have hne : i % 2 ≠ 1 := fun he => h ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
    change 2 ∣ i
    omega
  rw [hg] at hd
  omega

/-- Sharp lower bounds for primitive perfect squared squares. -/
theorem lowerBound {n : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}
    (ht : Tiling n S x y) (hg : S.gcd id = 1) :
    8 + n % 2 ≤ (odds S).card := by
  have hm := oddsMod S
  rw [ht.area, squareMod] at hm
  have hs := toStrips ht
  by_cases he : n % 2 = 0
  · have h := evenFive hs he (oddExists S hg)
    omega
  · have ho : n % 2 = 1 := by omega
    have h1 := notOne hs ho
    have h5 : (odds S).card ≠ 5 := by
      intro hc
      have heq := tripleEqual hs ho hc
      exact notFive hs ho hc heq (fiveLarge hs hc heq)
    omega

end SquareParity

namespace SquareParity

/-! ## Sharpness examples

The positions are obtained by reading the published tablecodes in order,
placing each square at the leftmost lowest available position.
* Side 110, order 22: https://mathworld.wolfram.com/PerfectSquareDissection.html
* Side 139, order 23: https://www.squaring.net/sq/ss/s-pss.html
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private def sizes110 : Finset ℕ :=
  {60, 50, 23, 27, 24, 22, 14, 7, 16, 8, 6, 12, 15, 13, 2, 28, 26, 4, 21, 3, 18, 17}

private def corner110 (i : ℕ) : ℕ × ℕ :=
  if i = 60 then (0, 0) else
  if i = 50 then (60, 0) else
  if i = 23 then (60, 50) else
  if i = 27 then (83, 50) else
  if i = 24 then (0, 60) else
  if i = 22 then (24, 60) else
  if i = 14 then (46, 60) else
  if i = 7 then (60, 73) else
  if i = 16 then (67, 73) else
  if i = 8 then (46, 74) else
  if i = 6 then (54, 74) else
  if i = 12 then (83, 77) else
  if i = 15 then (95, 77) else
  if i = 13 then (54, 80) else
  if i = 2 then (24, 82) else
  if i = 28 then (26, 82) else
  if i = 26 then (0, 84) else
  if i = 4 then (67, 89) else
  if i = 21 then (71, 89) else
  if i = 3 then (92, 89) else
  if i = 18 then (92, 92) else
  if i = 17 then (54, 93) else
  (0, 0)

theorem example110 : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Tiling 110 S x y ∧ S.gcd id = 1 ∧ (odds S).card = 8 := by
  refine ⟨sizes110, fun i => (corner110 i).1, fun i => (corner110 i).2,
    ⟨by decide, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals decide +kernel

private def sizes139 : Finset ℕ :=
  {80, 59, 21, 38, 26, 19, 15, 14, 27, 1, 13, 16, 18, 20, 7, 12, 33, 32, 8, 28, 24, 2, 22}

private def corner139 (i : ℕ) : ℕ × ℕ :=
  if i = 80 then (0, 0) else
  if i = 59 then (80, 0) else
  if i = 21 then (80, 59) else
  if i = 38 then (101, 59) else
  if i = 26 then (0, 80) else
  if i = 19 then (26, 80) else
  if i = 15 then (45, 80) else
  if i = 14 then (60, 80) else
  if i = 27 then (74, 80) else
  if i = 1 then (60, 94) else
  if i = 13 then (61, 94) else
  if i = 16 then (45, 95) else
  if i = 18 then (101, 97) else
  if i = 20 then (119, 97) else
  if i = 7 then (26, 99) else
  if i = 12 then (33, 99) else
  if i = 33 then (0, 106) else
  if i = 32 then (61, 107) else
  if i = 8 then (93, 107) else
  if i = 28 then (33, 111) else
  if i = 24 then (93, 115) else
  if i = 2 then (117, 115) else
  if i = 22 then (117, 117) else
  (0, 0)

theorem example139 : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Tiling 139 S x y ∧ S.gcd id = 1 ∧ (odds S).card = 9 := by
  refine ⟨sizes139, fun i => (corner139 i).1, fun i => (corner139 i).2,
    ⟨by decide, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals decide +kernel

end SquareParity
