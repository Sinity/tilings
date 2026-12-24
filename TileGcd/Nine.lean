module

public import TileGcd.Graph
public import TileGcd.Zero
public import TileGcd.One
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# Nine nonmultiples of every odd prime

The nonmultiples of an odd prime form a level graph, so the kernel-evaluated
search gives `nine_nonmult_odd`: in a primitive perfect squared square every
odd prime fails to divide at least nine sides. With the parity theorem this
proves `EightNonmultiples` and hence `delete_seven`: deleting at most seven
tiles never changes the gcd of the sides.
-/

namespace TileGcd
open Finset SquareParity TileGcd.Level TileGcd.Search

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

private lemma tele {R : Type*} [CommRing R] (φ : ℕ → R) (a i : ℕ) :
    ∑ q ∈ Ico a (a + i), (φ (q + 1) - φ q) = φ (a + i) - φ a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, sum_Ico_succ_top (Nat.le_add_right a i), ih]
    ring

/-- For every function of the height, its increments along the tiles weighted
by the sides add up to the increment along the board. -/
theorem potential {R : Type*} [CommRing R] (h : Rect W H S x y) (φ : ℕ → R) :
    ∑ i ∈ S, (i : R) * (φ (y i + i) - φ (y i)) = (W : R) * (φ H - φ 0) := by
  have e := weighted h (fun _ => (1 : R)) (fun q => φ (q + 1) - φ q)
  rw [sum_range_sub] at e
  simp only [seg, tele, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one,
    card_range] at e
  exact e

/-- Law at a level. Modulo `m`, the signed sides of the nonmultiples of `m` that
end at the height `v` balance: a tile counts `+i` if its top is at `v` and `-i`
if its bottom is. Only the board itself contributes on the right. -/
theorem level_law (h : Rect W H S x y) (m v : ℕ) :
    ∑ i ∈ nonmult m S, (i : ZMod m) *
        ((if y i + i = v then 1 else 0) - (if y i = v then 1 else 0)) =
      (W : ZMod m) * ((if H = v then 1 else 0) - (if 0 = v then 1 else 0)) := by
  rw [← potential h (fun t => if t = v then (1 : ZMod m) else 0), nonmult, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hd : m ∣ i
  · rw [ite_eq_right (not_not.mpr hd), (CharP.cast_eq_zero_iff (ZMod m) m i).mpr hd, zero_mul]
  · rw [ite_eq_left hd]

/-- Law at a residue class. Over all heights in one residue class modulo `m`,
the signed sides of the nonmultiples of `m` balance exactly, in the integers. -/
theorem class_law (h : Rect W H S x y) (m : ℕ) (ρ : ZMod m) :
    ∑ i ∈ nonmult m S, (i : ℤ) *
        ((if ((y i + i : ℕ) : ZMod m) = ρ then 1 else 0) - (if (y i : ZMod m) = ρ then 1 else 0)) =
      (W : ℤ) * ((if (H : ZMod m) = ρ then 1 else 0) - (if (0 : ZMod m) = ρ then 1 else 0)) := by
  have e := potential h (fun t : ℕ => if (t : ZMod m) = ρ then (1 : ℤ) else 0)
  simp only [Nat.cast_zero] at e
  rw [← e, nonmult, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hd : m ∣ i
  · rw [ite_eq_right (not_not.mpr hd), Nat.cast_add, (CharP.cast_eq_zero_iff (ZMod m) m i).mpr hd,
      add_zero, sub_self, mul_zero]
  · rw [ite_eq_left hd]

/-- The edge of a tile. -/
def edge (y : ℕ → ℕ) (i : ℕ) : ℕ × ℕ := (y i, y i + i)

lemma edge_inj (y : ℕ → ℕ) : Function.Injective (edge y) := by
  intro i j h
  simp only [edge, Prod.mk.injEq] at h
  omega

/-- The edges of the nonmultiples of `p`. -/
def edges (p : ℕ) (S : Finset ℕ) (y : ℕ → ℕ) : Finset (ℕ × ℕ) := (nonmult p S).image (edge y)

lemma edges_card (p : ℕ) (S : Finset ℕ) (y : ℕ → ℕ) :
    (edges p S y).card = (nonmult p S).card := card_image_of_injective _ (edge_inj y)

lemma sum_edges {R : Type*} [CommRing R] (h : Rect W H S x y) {p : ℕ} (δ : ℕ → R)
    (h0 : ∀ i ∈ S, p ∣ i → (i : R) * (δ (y i + i) - δ (y i)) = 0) :
    ∑ e ∈ edges p S y, G 1 δ e = (W : R) * (δ H - δ 0) := by
  rw [← potential h δ, edges, sum_image (fun i _ j _ e => edge_inj y e), nonmult, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases hd : p ∣ i
  · rw [ite_eq_right (not_not.mpr hd), h0 i hi hd]
  · rw [ite_eq_left hd]
    simp [G, edge]

lemma residue_eq {p i : ℕ} (hd : p ∣ i) (a : ℕ) : ((a + i : ℕ) : ZMod p) = a := by
  rw [Nat.cast_add, (CharP.cast_eq_zero_iff (ZMod p) p i).mpr hd, add_zero]

/-- The level graph when `p` divides both sides of the board. -/
theorem net_zero (h : Rect W H S x y) {p : ℕ} (hW : p ∣ W) (hH : p ∣ H) :
    Net p false (0, 0) (edges p S y) := by
  have hom : ∀ e, om false (0, 0) e = 1 := fun e => by simp [om]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    have := (h.fits i (mem_filter.mp hi).1).1
    simp only [edge]
    omega
  · intro e he f hf hh
    obtain ⟨i, -, rfl⟩ := mem_image.mp he
    obtain ⟨j, -, rfl⟩ := mem_image.mp hf
    simp only [edge] at hh
    rw [show i = j by omega]
  · intro e he hh
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    simp only [edge, Nat.cast_add] at hh
    exact cast_ne_zero hi (by linear_combination -hh)
  · intro v
    simp only [hom]
    rw [sum_edges h _ (fun i _ hd => by rw [(CharP.cast_eq_zero_iff (ZMod p) p i).mpr hd,
        zero_mul]),
      (CharP.cast_eq_zero_iff (ZMod p) p W).mpr hW, zero_mul]
  · intro ρ
    simp only [hom]
    rw [sum_edges h _ (fun i _ hd => by simp only [residue_eq hd, sub_self, mul_zero])]
    simp only [(CharP.cast_eq_zero_iff (ZMod p) p H).mpr hH, Nat.cast_zero, sub_self, mul_zero]

/-- The level graph of a square board whose side is not divisible by `p`. The
board is an edge of weight `-1`. -/
theorem net_one {n : ℕ} (h : Rect n n S x y) {p : ℕ} (hn : ¬ p ∣ n) (hlt : ∀ i ∈ S, i < n) :
    (0, n) ∉ edges p S y ∧ Net p true (0, n) (insert (0, n) (edges p S y)) := by
  have hnot : (0, n) ∉ edges p S y := by
    intro hm
    obtain ⟨i, hi, e⟩ := mem_image.mp hm
    simp only [edge, Prod.mk.injEq] at e
    have := hlt i (mem_filter.mp hi).1
    omega
  have hom : ∀ e ∈ edges p S y, om true (0, n) e = 1 := by
    intro e he
    rw [om, ite_eq_right]
    rintro ⟨-, rfl⟩
    exact hnot he
  have hbt : om true (0, n) (0, n) = -1 := by simp [om]
  have hpos := h.posW
  refine ⟨hnot, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact hpos
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    have := (h.fits i (mem_filter.mp hi).1).1
    simp only [edge]
    omega
  · intro e he f hf hh
    rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
    · rfl
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hf
      have := hlt j (mem_filter.mp hj).1
      simp only [edge] at hh
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp he
      have := hlt j (mem_filter.mp hj).1
      simp only [edge] at hh
      omega
    · obtain ⟨i, -, rfl⟩ := mem_image.mp he
      obtain ⟨j, -, rfl⟩ := mem_image.mp hf
      simp only [edge] at hh
      rw [show i = j by omega]
  · intro e he hh
    rcases mem_insert.mp he with rfl | he
    · simp only [Nat.cast_zero] at hh
      exact hn ((CharP.cast_eq_zero_iff (ZMod p) p n).mp hh.symm)
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    simp only [edge, Nat.cast_add] at hh
    exact cast_ne_zero hi (by linear_combination -hh)
  · intro v
    rw [sum_insert hnot, hbt, sum_congr rfl (fun e he => by rw [hom e he]),
      sum_edges h _ (fun i _ hd => by rw [(CharP.cast_eq_zero_iff (ZMod p) p i).mpr hd, zero_mul])]
    simp only [G]
    push_cast
    ring
  · intro ρ
    rw [sum_insert hnot, hbt, sum_congr rfl (fun e he => by rw [hom e he]),
      sum_edges h _ (fun i _ hd => by simp only [residue_eq hd, sub_self, mul_zero])]
    simp only [G]
    push_cast
    ring

/-! ## The bounds -/

private lemma holds_init {p : ℕ} (hp2 : p ≠ 2) (T : (ℕ → ZMod p) → Prop) :
    Holds p T ⟨0, [2], []⟩ :=
  ⟨Or.inl rfl, by simpa using hp2, fun q hq => by simp at hq⟩

/-- The first edge of the search. -/
private lemma no_net {p : ℕ} (pp : p.Prime) (hp2 : p ≠ 2) {bat : Bool} {bt : ℕ × ℕ}
    {A : Finset (ℕ × ℕ)} (N : Net p bat bt A) {K : ℕ} (hK : A.card ≤ K)
    {d M : ℕ} (hM : 0 < M) (hs : ∀ i < M, part K bat d M i = true)
    {e : ℕ × ℕ} (he : e ∈ A) (hb : bat = true → e = bt) : False := by
  have : Fact p.Prime := ⟨pp⟩
  have hlt := N.lt e he
  have hr := N.res e he
  have c0 : cl [0, 1] 0 = 0 := rfl
  have c1 : cl [0, 1] 1 = 1 := rfl
  have hi : img (fun i => if i = 0 then e.1 else e.2) (0, 1) = e := pr_of_lt hlt
  refine parts_sound hp2 N hK hM hs (fun i => if i = 0 then e.1 else e.2)
    (fun i => if i = 0 then (e.1 : ZMod p) else e.2)
    ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, by simp, ?_, ?_⟩, holds_init hp2 _, by simp, ?_, ?_, ?_⟩
  · intro i hi j hj h
    simp only [List.length_cons, List.length_nil] at hi hj
    split_ifs at h <;> omega
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [c0, c1]
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [c0, c1]
  · intro a ha b hb h
    interval_cases a <;> interval_cases b <;> simp_all
  · intro a ha
    exact ⟨a, ha, by interval_cases a <;> rfl⟩
  · intro f hf
    rw [List.mem_singleton.mp hf]
    simp
  · intro f hf
    rw [List.mem_singleton.mp hf, hi]
    exact he
  · intro f hf
    rw [List.mem_singleton.mp hf, hi]
    cases bat with
    | false => rfl
    | true => rw [hb rfl]; simp [Search.wt, om]
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    exact ⟨(0, 1), by simp, by simp only; omega⟩
  · intro hh
    exact ⟨by simp, hi.trans (hb hh)⟩
  · intro f hf
    rw [List.mem_singleton.mp hf]
    simp
  · intro i _ hi
    omega
  · intro _ j _ hj hA
    interval_cases j
    · exact absurd hA (N.not_self _)
    · simp

/-- For an odd prime, a nonempty level graph without the board edge has at
least nine edges. -/
theorem nine_le_of_net {p : ℕ} (pp : p.Prime) (hp2 : p ≠ 2) {bt : ℕ × ℕ}
    {A : Finset (ℕ × ℕ)} (N : Net p false bt A) (hA : A.Nonempty) : 9 ≤ A.card := by
  by_contra hlt
  obtain ⟨e, he⟩ := hA
  exact no_net pp hp2 N (K := 8) (by omega) (by norm_num) parts_zero he (by simp)

/-- For an odd prime, a level graph containing the board edge has at least ten
edges, the board included. -/
theorem ten_le_of_net {p : ℕ} (pp : p.Prime) (hp2 : p ≠ 2) {bt : ℕ × ℕ}
    {A : Finset (ℕ × ℕ)} (N : Net p true bt A) (hb : bt ∈ A) : 10 ≤ A.card := by
  by_contra hlt
  exact no_net pp hp2 N (K := 9) (by omega) (by norm_num) parts_one hb (fun _ => rfl)

/-- If an odd prime divides both sides of a primitive perfect squared
rectangle, it fails to divide at least nine of the sides of the tiles. -/
theorem nine_nonmult_of_dvd (h : Rect W H S x y) (hg : S.gcd id = 1) {p : ℕ} (pp : p.Prime)
    (hp2 : p ≠ 2) (hW : p ∣ W) (hH : p ∣ H) : 9 ≤ (nonmult p S).card := by
  rw [← edges_card p S y]
  exact nine_le_of_net pp hp2 (net_zero h hW hH) ((nonmult_nonempty hg pp.two_le).image _)

/-- On a square board whose side is not divisible by the odd prime `p`, at
least nine sides are not divisible by `p`. No primitivity is needed. -/
theorem nine_nonmult_of_not_dvd {n : ℕ} (h : Rect n n S x y) {p : ℕ} (pp : p.Prime)
    (hp2 : p ≠ 2) (hn : ¬ p ∣ n) : 9 ≤ (nonmult p S).card := by
  by_contra hlt
  have hside : ∀ i ∈ S, i < n := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := exists_mem_ne (by have := h.nontrivial; omega : 1 < S.card) i
    have fi := h.fits i hi
    have fj := h.fits j hj
    have := h.apart i hi j hj (Ne.symm hji)
    omega
  obtain ⟨hnot, N⟩ := net_one h hn hside
  have h10 := ten_le_of_net pp hp2 N (mem_insert_self _ _)
  rw [card_insert_of_notMem hnot, edges_card] at h10
  omega

/-- In a primitive perfect squared square every odd prime fails to divide at
least nine sides. -/
theorem nine_nonmult_odd {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) {p : ℕ}
    (pp : p.Prime) (hp2 : p ≠ 2) : 9 ≤ (nonmult p S).card := by
  by_cases hn : p ∣ n
  · exact nine_nonmult_of_dvd h hg pp hp2 hn hn
  · exact nine_nonmult_of_not_dvd h pp hp2 hn

/-- In a primitive perfect squared square every prime fails to divide at least
eight sides. -/
theorem eight_nonmult {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) {p : ℕ}
    (pp : p.Prime) : 8 ≤ (nonmult p S).card := by
  by_cases hp2 : p = 2
  · subst hp2
    exact eight_nonmult_two h hg
  · have := nine_nonmult_odd h hg pp hp2
    omega

/-- The same bound for every modulus `m ≥ 2`, prime or not. -/
theorem eight_nonmult_modulus {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) {m : ℕ}
    (hm : 2 ≤ m) : 8 ≤ (nonmult m S).card := by
  have pp := Nat.minFac_prime (by omega : m ≠ 1)
  have hsub : nonmult m.minFac S ⊆ nonmult m S := by
    intro i hi
    obtain ⟨hiS, hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, fun hd => hn ((Nat.minFac_dvd m).trans hd)⟩
  exact (eight_nonmult h hg pp).trans (card_le_card hsub)

/-- The hypothesis of `delete_seven_of` and `nine_ten_of`. -/
theorem eightNonmultiples : EightNonmultiples :=
  fun _ _ _ _ _ pp h hg => eight_nonmult h hg pp

/-- **Seven deletions.** Deleting at most seven tiles from a perfect squared
square never changes the gcd of the sides. -/
theorem delete_seven {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 7) :
    (S \ D).gcd id = S.gcd id := delete_seven_of eightNonmultiples h hc

/-- In a primitive perfect squared square of side `n`, at least nine sides are
not divisible by three if `3 ∣ n`, and at least ten otherwise. -/
theorem nine_ten {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) :
    9 + (if 3 ∣ n then 0 else 1) ≤ (nonmult 3 S).card := nine_ten_of eightNonmultiples h hg

/-- Deleting at most eight tiles can multiply the gcd only by a power of two. -/
theorem delete_eight {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 8)
    {p : ℕ} (pp : p.Prime) (hp2 : p ≠ 2) : ¬ p * S.gcd id ∣ (S \ D).gcd id := by
  obtain ⟨W', H', S', D', x', y', h', hg', hW, hH, -, hD', e, -⟩ := transfer h D
  have gpos := gcd_pos h
  have hWH : W' = H' := Nat.eq_of_mul_eq_mul_left gpos (hW.symm.trans hH)
  subst hWH
  intro hdvd
  rw [e, mul_comm p] at hdvd
  have hp : p ∣ (S' \ D').gcd id := (Nat.mul_dvd_mul_iff_left gpos).mp hdvd
  have h9 := nine_nonmult_odd h' hg' pp hp2
  have sub : nonmult p S' ⊆ D' := by
    intro i hi
    obtain ⟨hiS, hni⟩ := mem_filter.mp hi
    by_contra hiD
    exact hni (hp.trans (Finset.gcd_dvd (f := id) (mem_sdiff.mpr ⟨hiS, hiD⟩)))
  have := card_le_card sub
  omega

end TileGcd
