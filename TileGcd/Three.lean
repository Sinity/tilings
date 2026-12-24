module

public import TileGcd.Mod3
public import TileGcd.Five

@[expose] public section

/-!
# Five nonmultiples of three in every rectangle

In a primitive perfect squared rectangle at least five sides are not multiples of three
(`five_nonmult_of_three`); `Witness.witness_three` attains it. The number of nonmultiples is
the area modulo three, so only three and four have to be excluded.

* Three: one board side, say `W`, is a multiple of three and `H` is not. If all three tiles have
  the same residue, every row meets all of them or none, so they have the same size. Otherwise
  `a ≡ b ≡ -c`. Every row through `c` meets exactly one of `a`, `b`. If `H ≡ a`, a column through
  `c` meets all three tiles, and then two tiles share a row and a column. If `H ≡ c`, the
  tiles `a` and `b` meet the same columns.
* Four: by `six_nonmult_of_residue` all four sides have the residue of `W ≡ H`. So every
  row and column meets one or four of the tiles. If a column meets all four, then at least three
  begin together and at least three end together, so two have the same size. If
  every row and column meets one tile, the second tile from the left begins at a
  nonmultiple of three, but the tiles to its left are multiples of three.
-/

namespace TileGcd
open Finset SquareParity

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- The part of the tile `i` in a section at `p`: its side or nothing. -/
private def part (z : ℕ → ℕ) (i p : ℕ) : ℕ := if p ∈ seg z i then i else 0

/-- Which of three tiles a section can meet, if `a ≡ b ≢ c` and the sum of the parts is `R`. -/
private lemma mixed_table {z : ℕ → ℕ} {a b c p R : ℕ} (ha : a % 3 ≠ 0) (hc : c % 3 ≠ 0)
    (hr : a % 3 = b % 3) (hr' : a % 3 ≠ c % 3)
    (hs : (part z a p + part z b p + part z c p) % 3 = R % 3) :
    (R % 3 = 0 → p ∈ seg z c → p ∈ seg z a ∨ p ∈ seg z b) ∧
    (R % 3 = a % 3 → p ∈ seg z c → p ∈ seg z a ∧ p ∈ seg z b) ∧
    (R % 3 = c % 3 → (p ∈ seg z a ↔ p ∈ seg z b)) := by
  unfold part at hs
  refine ⟨fun e h3 => ?_, fun e h3 => ?_, fun e => ?_⟩
  · by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp only [h1, h2, h3, ite_true, ite_false] at hs
    omega
  · by_cases h1 : p ∈ seg z a <;> by_cases h2 : p ∈ seg z b
    · exact ⟨h1, h2⟩
    all_goals
      simp only [h1, h2, h3, ite_true, ite_false] at hs
      omega
  · by_cases h1 : p ∈ seg z a <;> by_cases h2 : p ∈ seg z b
    · exact iff_of_true h1 h2
    · by_cases h3 : p ∈ seg z c <;> simp only [h1, h2, h3, ite_true, ite_false] at hs <;> omega
    · by_cases h3 : p ∈ seg z c <;> simp only [h1, h2, h3, ite_true, ite_false] at hs <;> omega
    · exact iff_of_false h1 h2

/-- If all three residues are equal, a section with sum zero meets all tiles or none. -/
private lemma equal_table {z : ℕ → ℕ} {a b c p : ℕ} (ha : a % 3 ≠ 0) (hr : a % 3 = b % 3)
    (hr' : a % 3 = c % 3) (hs : (part z a p + part z b p + part z c p) % 3 = 0) :
    p ∈ seg z a ↔ p ∈ seg z b := by
  unfold part at hs
  by_cases h1 : p ∈ seg z a <;> by_cases h2 : p ∈ seg z b
  · exact iff_of_true h1 h2
  · by_cases h3 : p ∈ seg z c <;> simp only [h1, h2, h3, ite_true, ite_false] at hs <;> omega
  · by_cases h3 : p ∈ seg z c <;> simp only [h1, h2, h3, ite_true, ite_false] at hs <;> omega
  · exact iff_of_false h1 h2

/-- Tiles that meet the same sections have the same size. -/
private lemma same_size {z : ℕ → ℕ} {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (fa : z a + a ≤ n)
    (fb : z b + b ≤ n) (key : ∀ p < n, (p ∈ seg z a ↔ p ∈ seg z b)) : a = b := by
  have k1 := key (z a) (by omega)
  have k2 := key (z b) (by omega)
  have k3 := key (z a + a - 1) (by omega)
  have k4 := key (z b + b - 1) (by omega)
  simp only [mem_seg] at k1 k2 k3 k4
  omega

private lemma part_sum (h : Rect W H S x y) {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : nonmult 3 S = {a, b, c}) {p : ℕ} (hp : p < W) :
    (part x a p + part x b p + part x c p) % 3 = H % 3 := by
  have h1 := colMod h 3 hp
  rw [hE, cut, sum_filter, sum_insert (by simp [hab, hac]), sum_pair hbc] at h1
  refine (ZMod.natCast_eq_natCast_iff' _ _ 3).mp ?_
  rw [← h1]
  simp only [part, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_assoc]

/-- Three tiles, the residues of `a` and `b` equal and that of `c` different. -/
private lemma mixed_absurd {a b c : ℕ} (hab : a ≠ b) (hW : W % 3 = 0) (hH : H % 3 ≠ 0)
    (ha : a % 3 ≠ 0) (hc : c % 3 ≠ 0) (hr : a % 3 = b % 3) (hr' : a % 3 ≠ c % 3)
    (fa : 0 < a ∧ x a + a ≤ W ∧ y a + a ≤ H) (fb : 0 < b ∧ x b + b ≤ W ∧ y b + b ≤ H)
    (fc : 0 < c ∧ x c + c ≤ W ∧ y c + c ≤ H)
    (sac : x a + a ≤ x c ∨ x c + c ≤ x a ∨ y a + a ≤ y c ∨ y c + c ≤ y a)
    (sbc : x b + b ≤ x c ∨ x c + c ≤ x b ∨ y b + b ≤ y c ∨ y c + c ≤ y b)
    (col : ∀ p < W, (part x a p + part x b p + part x c p) % 3 = H % 3)
    (row : ∀ p < H, (part y a p + part y b p + part y c p) % 3 = W % 3) : False := by
  by_cases hHa : H % 3 = a % 3
  · obtain ⟨h1, h2⟩ := (mixed_table ha hc hr hr' (col (x c) (by omega))).2.1 hHa
      (mem_seg.mpr (by omega))
    have h3 := (mixed_table ha hc hr hr' (row (y c) (by omega))).1 hW (mem_seg.mpr (by omega))
    simp only [mem_seg] at h1 h2 h3
    rcases h3 with h3 | h3 <;> omega
  · exact hab (same_size fa.1 fb.1 fa.2.1 fb.2.1 fun p hp =>
      (mixed_table ha hc hr hr' (col p hp)).2.2 (by omega))

/-- Three nonmultiples of three are impossible when three divides only the width. -/
private lemma three_absurd (h : Rect W H S x y) (hW : W % 3 = 0) (hH : H % 3 ≠ 0)
    (hk : (nonmult 3 S).card = 3) : False := by
  obtain ⟨a, b, c, hab, hac, hbc, hE⟩ := card_eq_three.mp hk
  have mem (i : ℕ) (hi : i ∈ nonmult 3 S) : i ∈ S ∧ i % 3 ≠ 0 := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    exact ⟨h1, fun h3 => h2 (Nat.dvd_of_mod_eq_zero h3)⟩
  obtain ⟨aS, ha⟩ := mem a (by simp [hE])
  obtain ⟨bS, hb⟩ := mem b (by simp [hE])
  obtain ⟨cS, hc⟩ := mem c (by simp [hE])
  have fa := h.fits a aS
  have fb := h.fits b bS
  have fc := h.fits c cS
  have sab := h.apart a aS b bS hab
  have sac := h.apart a aS c cS hac
  have sbc := h.apart b bS c cS hbc
  have col (p : ℕ) (hp : p < W) := part_sum h hab hac hbc hE hp
  have row (p : ℕ) (hp : p < H) := part_sum h.swap hab hac hbc hE hp
  by_cases r1 : a % 3 = b % 3
  · by_cases r2 : a % 3 = c % 3
    · exact hab (same_size fa.1 fb.1 fa.2.2 fb.2.2 fun p hp =>
        equal_table ha r1 r2 ((row p hp).trans hW))
    · exact mixed_absurd hab hW hH ha hc r1 r2 fa fb fc sac sbc col row
  · by_cases r2 : a % 3 = c % 3
    · exact mixed_absurd hac hW hH ha hb r2 r1 fa fc fb sab (by omega)
        (fun p hp => (congrArg (· % 3) (add_right_comm _ _ _)).trans (col p hp))
        (fun p hp => (congrArg (· % 3) (add_right_comm _ _ _)).trans (row p hp))
    · exact mixed_absurd hbc hW hH hb ha (by omega) (by omega) fb fc fa (by omega) (by omega)
        (fun p hp => (congrArg (· % 3) (add_rotate _ _ _).symm).trans (col p hp))
        (fun p hp => (congrArg (· % 3) (add_rotate _ _ _).symm).trans (row p hp))

/-- If all nonmultiples have the residue of `H`, every column meets one of them modulo three. -/
private lemma card_cut (h : Rect W H S x y) (hH : (H : ZMod 3) ≠ 0)
    (hN : ∀ i ∈ nonmult 3 S, (i : ZMod 3) = H) {p : ℕ} (hp : p < W) :
    (cut (nonmult 3 S) x p).card % 3 = 1 := by
  have h1 := colMod h 3 hp
  have h0 (i : ℕ) (hi : i ∈ cut (nonmult 3 S) x p) : (i : ZMod 3) = H :=
    hN i (mem_filter.mp hi).1
  rw [sum_congr rfl h0, sum_const, nsmul_eq_mul] at h1
  have h2 : (((cut (nonmult 3 S) x p).card : ℕ) : ZMod 3) = (1 : ℕ) := by
    have := Fact.mk Nat.prime_three
    exact mul_right_cancel₀ hH (by rw [h1, Nat.cast_one, one_mul])
  exact (ZMod.natCast_eq_natCast_iff' _ _ 3).mp h2

/-- No column meets all four tiles. -/
private lemma column_absurd (h : Rect W H S x y) (hk : (nonmult 3 S).card = 4)
    (hcol : ∀ p < W, (cut (nonmult 3 S) x p).card % 3 = 1) {p : ℕ}
    (hp : cut (nonmult 3 S) x p = nonmult 3 S) : False := by
  set O := nonmult 3 S with hO
  have hne : O.Nonempty := card_pos.mp (by omega)
  have fits (i : ℕ) (hi : i ∈ O) := h.fits i (mem_filter.mp hi).1
  have through (i : ℕ) (hi : i ∈ O) : x i ≤ p ∧ p < x i + i := by
    rw [← hp] at hi
    exact mem_seg.mp (mem_filter.mp hi).2
  have one {q i : ℕ} (hq : q < W) (hi : i ∈ O) (hn : q ∉ seg x i) : (cut O x q).card ≤ 1 := by
    have h1 := hcol q hq
    have h2 : (cut O x q).card < O.card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun e => by
        rw [← e] at hi
        exact hn (mem_filter.mp hi).2⟩)
    omega
  obtain ⟨i, hi, hmax⟩ := exists_max_image O x hne
  obtain ⟨j, hj, hmin⟩ := exists_min_image O (fun k => x k + k) hne
  have starts : (O.filter fun k => ¬ x k = x i).card ≤ 1 := by
    rcases Nat.eq_zero_or_pos (x i) with h0 | h0
    · have : (O.filter fun k => ¬ x k = x i) = ∅ :=
        filter_eq_empty_iff.mpr fun k hk => by
          have := hmax k hk
          omega
      rw [this, card_empty]
      exact Nat.zero_le _
    · have f1 := fits i hi
      refine (card_le_card fun k hk => ?_).trans
        (one (q := x i - 1) (by omega) hi fun h => by have := mem_seg.mp h; omega)
      obtain ⟨hk, hki⟩ := mem_filter.mp hk
      have := hmax k hk
      have := through k hk
      have := through i hi
      exact mem_filter.mpr ⟨hk, mem_seg.mpr (by omega)⟩
  have ends : (O.filter fun k => ¬ x k + k = x j + j).card ≤ 1 := by
    by_cases h0 : x j + j < W
    · refine (card_le_card fun k hk => ?_).trans
        (one h0 hj fun h => by have := mem_seg.mp h; omega)
      obtain ⟨hk, hkj⟩ := mem_filter.mp hk
      have := hmin k hk
      have := through k hk
      have := through j hj
      exact mem_filter.mpr ⟨hk, mem_seg.mpr (by omega)⟩
    · have : (O.filter fun k => ¬ x k + k = x j + j) = ∅ :=
        filter_eq_empty_iff.mpr fun k hk => by
          have := hmin k hk
          have := fits k hk
          omega
      rw [this, card_empty]
      exact Nat.zero_le _
  have h1 : 1 < (O.filter fun k => x k = x i ∧ x k + k = x j + j).card := by
    have h2 : O ⊆ (O.filter fun k => x k = x i ∧ x k + k = x j + j) ∪
        ((O.filter fun k => ¬ x k = x i) ∪ O.filter fun k => ¬ x k + k = x j + j) := by
      intro k hk
      simp only [mem_union, mem_filter, hk, true_and]
      tauto
    have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h1
  obtain ⟨-, a1, a2⟩ := mem_filter.mp ha
  obtain ⟨-, b1, b2⟩ := mem_filter.mp hb
  omega

/-- Four nonmultiples of three cannot all have the residue of the board sides. -/
private lemma four_absurd (h : Rect W H S x y) (hWH : (W : ZMod 3) = H) (hH : (H : ZMod 3) ≠ 0)
    (hN : ∀ i ∈ nonmult 3 S, (i : ZMod 3) = H) (hk : (nonmult 3 S).card = 4) : False := by
  have hcol (p : ℕ) (hp : p < W) := card_cut h hH hN hp
  have hrow (p : ℕ) (hp : p < H) :=
    card_cut h.swap (hWH ▸ hH) (fun i hi => (hN i hi).trans hWH.symm) hp
  have one {z : ℕ → ℕ} {p : ℕ} (h1 : (cut (nonmult 3 S) z p).card % 3 = 1)
      (h2 : cut (nonmult 3 S) z p ≠ nonmult 3 S) : (cut (nonmult 3 S) z p).card = 1 := by
    have h3 : (cut (nonmult 3 S) z p).card < (nonmult 3 S).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, h2⟩)
    omega
  have col1 (p : ℕ) (hp : p < W) := one (hcol p hp) fun e => column_absurd h hk hcol e
  have row1 (p : ℕ) (hp : p < H) := one (hrow p hp) fun e => column_absurd h.swap hk hrow e
  have fits (i : ℕ) (hi : i ∈ nonmult 3 S) := h.fits i (mem_filter.mp hi).1
  -- the first tile and the next one
  obtain ⟨t, ht⟩ := card_eq_one.mp (col1 0 h.posW)
  obtain ⟨tO, t0⟩ := mem_filter.mp (ht ▸ mem_singleton_self t : t ∈ cut (nonmult 3 S) x 0)
  have t0 := mem_seg.mp t0
  have sep (i : ℕ) (hi : i ∈ nonmult 3 S) (hit : i ≠ t) : t ≤ x i := by
    by_contra! hlt
    have fi := fits i hi
    have h1 : i ∈ cut (nonmult 3 S) x (x i) := mem_filter.mpr ⟨hi, mem_seg.mpr (by omega)⟩
    have h2 : t ∈ cut (nonmult 3 S) x (x i) := mem_filter.mpr ⟨tO, mem_seg.mpr (by omega)⟩
    exact hit (card_le_one.mp (col1 (x i) (by omega)).le i h1 t h2)
  obtain ⟨j, hj, hjt⟩ := exists_mem_ne (by omega : 1 < (nonmult 3 S).card) t
  have tW : t < W := by
    have := sep j hj hjt
    have := fits j hj
    omega
  obtain ⟨k, hk'⟩ := card_eq_one.mp (col1 t tW)
  obtain ⟨kO, k0⟩ := mem_filter.mp (hk' ▸ mem_singleton_self k : k ∈ cut (nonmult 3 S) x t)
  have k0 := mem_seg.mp k0
  have hkt : x k = t := by
    have := sep k kO (by rintro rfl; omega)
    omega
  have fk := fits k kO
  have hy : y k ∈ seg y k := mem_seg.mpr (by omega)
  have hleft := leftMod h 3 (mem_filter.mp kO).1 hy
  have hempty : (cut (nonmult 3 S) y (y k)).filter (fun j => x j < x k) = ∅ := by
    refine filter_eq_empty_iff.mpr fun i hi => ?_
    rw [card_le_one.mp (row1 (y k) (by omega)).le i hi k (mem_filter.mpr ⟨kO, hy⟩)]
    exact lt_irrefl _
  rw [hempty, sum_empty, hkt] at hleft
  exact cast_ne_zero tO hleft.symm

/-- **In a primitive perfect squared rectangle at least five sides are not multiples of three.** -/
theorem five_nonmult_of_three (h : Rect W H S x y) (hg : S.gcd id = 1) :
    5 ≤ (nonmult 3 S).card := by
  have h3 := three_nonmult h hg (m := 3) (by norm_num)
  have hc := card_mod_three h
  rw [Nat.mul_mod] at hc
  by_contra hlt
  rcases (by omega : (nonmult 3 S).card = 3 ∨ (nonmult 3 S).card = 4) with hk | hk
  · rw [hk] at hc
    have hW : W % 3 = 0 ∨ W % 3 = 1 ∨ W % 3 = 2 := by omega
    have hH : H % 3 = 0 ∨ H % 3 = 1 ∨ H % 3 = 2 := by omega
    by_cases h0 : W % 3 = 0 ∧ H % 3 = 0
    · have := five_nonmult h hg (m := 3) (by norm_num) (Nat.dvd_of_mod_eq_zero h0.1)
        (Nat.dvd_of_mod_eq_zero h0.2)
      omega
    · rcases hW with hW | hW | hW <;> rcases hH with hH | hH | hH <;> rw [hW, hH] at hc
      all_goals first
        | omega
        | exact three_absurd h (by omega) (by omega) hk
        | exact three_absurd h.swap (by omega) (by omega) hk
  · rw [hk] at hc
    have hres : W % 3 = H % 3 ∧ H % 3 ≠ 0 := by
      have hW : W % 3 = 0 ∨ W % 3 = 1 ∨ W % 3 = 2 := by omega
      have hH : H % 3 = 0 ∨ H % 3 = 1 ∨ H % 3 = 2 := by omega
      rcases hW with hW | hW | hW <;> rcases hH with hH | hH | hH <;> rw [hW, hH] at hc ⊢ <;> omega
    have hWH : (W : ZMod 3) = H := (ZMod.natCast_eq_natCast_iff' _ _ 3).mpr hres.1
    have hH0 : (H : ZMod 3) ≠ 0 := fun e =>
      hres.2 (Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff (ZMod 3) 3 H).mp e))
    have := Fact.mk Nat.prime_three
    refine four_absurd h hWH hH0 ?_ hk
    by_contra! hN
    have := six_nonmult_of_residue h (by norm_num) hWH hH0 hN
    omega

end TileGcd
