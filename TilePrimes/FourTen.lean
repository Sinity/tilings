module

public import TileGcd.Four

@[expose] public section

/-!
# Nine deletions never multiply the gcd by four

A primitive perfect squared square has at least ten sides that are not multiples of four. If four
divides the side, this is `ten_nonmult_four`. If the side is odd, there would be nine odd sides
and no side that is `2` modulo `4`; the class law, the area modulo `16` and the Cauchy-Schwarz
inequality exclude this (`not_nine`). If the side is `2` modulo `4`, the only case left has eight
odd sides and one side `t` that is `2` modulo `4`. On each axis the class law modulo `4` and the area modulo `16` leave two
patterns for the four groups of odd tiles, with two groups of a single tile. The two axes have the
same sum of signed sides, so the single tiles are the same on both axes, and this fixes the parity
of (group on one axis) + (group on the other) for every odd tile. But the corners of the tiles in
the residue class `(1, 1)` cancel (SW, NE against SE, NW), `t` has exactly one corner there, and an
odd tile with a corner of the opposite sign there has the wrong parity.
-/

namespace TileGcd
open Finset

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

lemma grp_lt (y : ℕ → ℕ) (i : ℕ) : grp y i < 4 := by
  unfold grp
  split_ifs <;> omega

lemma term2 (i b r : ℕ) (hr : r < 4) :
    (i : ℤ) * ((if (b + i) % 4 = (r + 1) % 4 then 1 else 0) - (if b % 4 = (r + 1) % 4 then 1 else 0))
      = (if i % 2 = 1 ∧ (if i % 4 = 1 then b % 4 else (b + i) % 4) = r then sgn i else 0)
        - (if i % 2 = 1 ∧ (if i % 4 = 1 then b % 4 else (b + i) % 4) = (r + 1) % 4
            then sgn i else 0)
        + (if i % 4 = 2 then (i : ℤ) * ((if (b + 2) % 4 = (r + 1) % 4 then 1 else 0)
            - (if b % 4 = (r + 1) % 4 then 1 else 0)) else 0) := by
  unfold sgn
  split_ifs <;> omega

/-- The class law modulo `4` when exactly one side `t` is `2` modulo `4`. -/
lemma sum_part2 (h : Rect W H S x y) {t : ℕ} (ht : {i ∈ S | i % 4 = 2} = {t}) {r : ℕ}
    (hr : r < 4) :
    ∑ i ∈ part S y r, sgn i - ∑ i ∈ part S y ((r + 1) % 4), sgn i
      + (t : ℤ) * ((if (y t + 2) % 4 = (r + 1) % 4 then 1 else 0)
          - (if y t % 4 = (r + 1) % 4 then 1 else 0))
      = (W : ℤ) * ((if H % 4 = (r + 1) % 4 then 1 else 0) - (if 0 % 4 = (r + 1) % 4 then 1 else 0)) := by
  have e := potential h (fun u : ℕ => if u % 4 = (r + 1) % 4 then (1 : ℤ) else 0)
  beta_reduce at e
  rw [sum_congr rfl fun i _ => term2 i (y i) r hr, sum_add_distrib, sum_sub_distrib] at e
  rw [← sum_filter, ← sum_filter, ← sum_filter, ht, sum_singleton] at e
  exact e

lemma sq_mod2 (i : ℕ) :
    (16 : ℤ) ∣ (i : ℤ) ^ 2 - (if i % 2 = 1 then 2 * sgn i - 1 else 0)
      - (if i % 4 = 2 then 4 else 0) := by
  unfold sgn
  obtain ⟨q, hq⟩ : ∃ q, q = i / 4 := ⟨_, rfl⟩
  obtain e | e | e | e : i = 4 * q ∨ i = 4 * q + 1 ∨ i = 4 * q + 2 ∨ i = 4 * q + 3 := by omega
  · have h1 : ¬ i % 2 = 1 := by omega
    have h2 : ¬ i % 4 = 2 := by omega
    refine ⟨(q : ℤ) ^ 2, ?_⟩
    rw [ite_eq_right h1, ite_eq_right h2, e]; push_cast; ring
  · have h1 : i % 2 = 1 := by omega
    have h2 : ¬ i % 4 = 2 := by omega
    have h3 : i % 4 = 1 := by omega
    refine ⟨(q : ℤ) ^ 2, ?_⟩
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, e]; push_cast; ring
  · have h1 : ¬ i % 2 = 1 := by omega
    have h2 : i % 4 = 2 := by omega
    refine ⟨(q : ℤ) ^ 2 + q, ?_⟩
    rw [ite_eq_right h1, ite_eq_left h2, e]; push_cast; ring
  · have h1 : i % 2 = 1 := by omega
    have h2 : ¬ i % 4 = 2 := by omega
    have h3 : ¬ i % 4 = 1 := by omega
    refine ⟨((q : ℤ) + 1) ^ 2, ?_⟩
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, e]; push_cast; ring

/-- The tile alone in a group on one axis and the tile alone in a group on the other axis, with the
same signed side, are the same tile. -/
lemma cross_single {r r' : ℕ} (h1 : #(part S y r) = 1) (h2 : #(part S x r') = 1)
    (e : ∑ i ∈ part S y r, sgn i = ∑ i ∈ part S x r', sgn i) :
    ∀ i ∈ S, i % 2 = 1 → (grp y i = r ↔ grp x i = r') := by
  obtain ⟨a, ha⟩ := card_eq_one.mp h1
  obtain ⟨b, hb⟩ := card_eq_one.mp h2
  have ma := (mem_filter.mp (ha ▸ mem_singleton_self a : a ∈ part S y r)).2
  have mb := (mem_filter.mp (hb ▸ mem_singleton_self b : b ∈ part S x r')).2
  rw [ha, hb, sum_singleton, sum_singleton] at e
  have ab : a = b := by
    unfold sgn at e
    split_ifs at e <;> omega
  subst ab
  intro i hi ho
  constructor
  · intro g
    have m : i ∈ part S y r := mem_filter.mpr ⟨hi, ho, g⟩
    rw [ha, mem_singleton] at m
    rw [m]
    exact mb.2
  · intro g
    have m : i ∈ part S x r' := mem_filter.mpr ⟨hi, ho, g⟩
    rw [hb, mem_singleton] at m
    rw [m]
    exact ma.2

lemma res (a r : ℤ) (k : ℕ) (m : 4 ∣ a - k) (h : a % 4 = r) : (k : ℤ) % 4 = r := by omega

/-- The counting step when the tile `t` would start in an even class. -/
lemma even_false (u v : ℤ) (k0 k1 k2 k3 : ℕ)
    (m0 : 4 ∣ u - k0) (m1 : 4 ∣ u - k1) (m2 : 4 ∣ v - k2) (m3 : 4 ∣ v - k3)
    (c : (8 : ℤ) = k0 + k1 + k2 + k3) (hs : 4 ∣ u + v - 2) (d : 4 ∣ u - v)
    (n01 : ¬ (k0 = 1 ∧ k1 = 1)) (n23 : ¬ (k2 = 1 ∧ k3 = 1)) : False := by
  have ho : (u % 4 = 1 ∧ v % 4 = 1) ∨ (u % 4 = 3 ∧ v % 4 = 3) := by
    clear m0 m1 m2 m3 c n01 n23
    omega
  rcases ho with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have r0 := res u 1 k0 m0 hu
    have r1 := res u 1 k1 m1 hu
    have r2 := res v 1 k2 m2 hv
    have r3 := res v 1 k3 m3 hv
    clear m0 m1 m2 m3 hs d hu hv
    omega
  · have r0 := res u 3 k0 m0 hu
    have r1 := res u 3 k1 m1 hu
    have r2 := res v 3 k2 m2 hv
    have r3 := res v 3 k3 m3 hv
    clear m0 m1 m2 m3 hs d hu hv
    omega

/-- One axis. The class law and the area modulo `16`: the tile `t` starts in an odd class, three of
the four signed sums are determined by the fourth, and the groups have `3, 1, 3, 1` or `1, 3, 1, 3`
tiles. -/
lemma pattern {n : ℕ} (h : Rect n n S x y) (hn : n % 4 = 2) {t : ℕ}
    (ht : {i ∈ S | i % 4 = 2} = {t}) (h8 : #{i ∈ S | i % 2 = 1} = 8) :
    ∑ i ∈ part S y 0, sgn i = ∑ i ∈ part S y 3, sgn i + n ∧
    ((y t % 4 = 1 ∧ ∑ i ∈ part S y 1, sgn i = ∑ i ∈ part S y 3, sgn i + n - t ∧
        ∑ i ∈ part S y 2, sgn i = ∑ i ∈ part S y 3, sgn i - t) ∨
      (y t % 4 = 3 ∧ ∑ i ∈ part S y 1, sgn i = ∑ i ∈ part S y 3, sgn i + n + t ∧
        ∑ i ∈ part S y 2, sgn i = ∑ i ∈ part S y 3, sgn i + t)) ∧
    ((#(part S y 0) = 3 ∧ #(part S y 1) = 1 ∧ #(part S y 2) = 3 ∧ #(part S y 3) = 1) ∨
      (#(part S y 0) = 1 ∧ #(part S y 1) = 3 ∧ #(part S y 2) = 1 ∧ #(part S y 3) = 3)) := by
  have tm : t % 4 = 2 :=
    (mem_filter.mp (ht ▸ mem_singleton_self t : t ∈ {i ∈ S | i % 4 = 2})).2
  have e0 := sum_part2 h ht (r := 0) (by omega)
  have e1 := sum_part2 h ht (r := 1) (by omega)
  have e2 := sum_part2 h ht (r := 2) (by omega)
  have e3 := sum_part2 h ht (r := 3) (by omega)
  have m0 := sum_mod (S := S) (y := y) 0
  have m1 := sum_mod (S := S) (y := y) 1
  have m2 := sum_mod (S := S) (y := y) 2
  have m3 := sum_mod (S := S) (y := y) 3
  have c := sum_groups (S := S) (y := y) fun _ => 1
  have s := sum_groups (S := S) (y := y) sgn
  simp only [sum_const, nsmul_eq_mul, mul_one, h8] at c
  have a : (16 : ℤ) ∣ (n * n : ℕ) - (2 * ∑ i ∈ S with i % 2 = 1, sgn i - 8) - 4 := by
    have d := dvd_sum fun i (_ : i ∈ S) => sq_mod2 i
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter, sum_sub_distrib,
      ← mul_sum] at d
    simp only [sum_const, nsmul_eq_mul, mul_one, h8, ht, card_singleton, Nat.cast_one,
      one_mul] at d
    rw [← h.area]
    push_cast at d ⊢
    exact d
  obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
  have nn : n * n = 16 * (q * q + q) + 4 := by rw [hq]; ring
  have n01 := not_single (S := S) (y := y) (r := 0) (r' := 1) (by decide)
  have n02 := not_single (S := S) (y := y) (r := 0) (r' := 2) (by decide)
  have n03 := not_single (S := S) (y := y) (r := 0) (r' := 3) (by decide)
  have n12 := not_single (S := S) (y := y) (r := 1) (r' := 2) (by decide)
  have n13 := not_single (S := S) (y := y) (r := 1) (r' := 3) (by decide)
  have n23 := not_single (S := S) (y := y) (r := 2) (r' := 3) (by decide)
  rw [s] at a
  simp only [Nat.reduceAdd, Nat.reduceMod] at e0 e1 e2 e3
  have hb : y t % 4 = 0 ∨ y t % 4 = 1 ∨ y t % 4 = 2 ∨ y t % 4 = 3 := by omega
  have hb1 : (y t + 2) % 4 = (y t % 4 + 2) % 4 := by omega
  generalize ∑ i ∈ part S y 0, sgn i = a0 at *
  generalize ∑ i ∈ part S y 1, sgn i = a1 at *
  generalize ∑ i ∈ part S y 2, sgn i = a2 at *
  generalize ∑ i ∈ part S y 3, sgn i = a3 at *
  generalize #(part S y 0) = k0 at *
  generalize #(part S y 1) = k1 at *
  generalize #(part S y 2) = k2 at *
  generalize #(part S y 3) = k3 at *
  generalize n * n = A at *
  generalize q * q + q = B at *
  replace n01 : ¬ (k0 = 1 ∧ k1 = 1 ∧ a0 = a1) := fun u => n01 u.1 u.2.1 u.2.2
  replace n23 : ¬ (k2 = 1 ∧ k3 = 1 ∧ a2 = a3) := fun u => n23 u.1 u.2.1 u.2.2
  clear n02 n03 n12 n13 s
  push_cast at c
  subst nn
  rcases hb with hb | hb | hb | hb
  · exfalso
    rw [hb] at hb1
    simp [hb, hb1, hn] at e0 e1 e2 e3
    obtain rfl : a0 = a1 := by omega
    obtain rfl : a2 = a3 := by omega
    exact even_false a0 a2 k0 k1 k2 k3 m0 m1 m2 m3 c
      (by clear m0 m1 m2 m3 c n01 n23; omega) (by clear m0 m1 m2 m3 c n01 n23; omega)
      (fun u => n01 ⟨u.1, u.2, rfl⟩) (fun u => n23 ⟨u.1, u.2, rfl⟩)
  · rw [hb] at hb1
    simp [hb, hb1, hn] at e0 e1 e2 e3
    clear n01 n23
    have f0 : a0 = a3 + n := by omega
    have f1 : a1 = a3 + n - t := by omega
    have f2 : a2 = a3 - t := by omega
    subst f0 f1 f2
    refine ⟨rfl, Or.inl ⟨hb, rfl, rfl⟩, ?_⟩
    clear e0 e1 e2 e3
    omega
  · exfalso
    rw [hb] at hb1
    simp [hb, hb1, hn] at e0 e1 e2 e3
    obtain rfl : a0 = a1 := by omega
    obtain rfl : a2 = a3 := by omega
    exact even_false a0 a2 k0 k1 k2 k3 m0 m1 m2 m3 c
      (by clear m0 m1 m2 m3 c n01 n23; omega) (by clear m0 m1 m2 m3 c n01 n23; omega)
      (fun u => n01 ⟨u.1, u.2, rfl⟩) (fun u => n23 ⟨u.1, u.2, rfl⟩)
  · rw [hb] at hb1
    simp [hb, hb1, hn] at e0 e1 e2 e3
    clear n01 n23
    have f0 : a0 = a3 + n := by omega
    have f1 : a1 = a3 + n + t := by omega
    have f2 : a2 = a3 + t := by omega
    subst f0 f1 f2
    refine ⟨rfl, Or.inr ⟨hb, rfl, rfl⟩, ?_⟩
    clear e0 e1 e2 e3
    omega

lemma tele_class (m c a i : ℕ) :
    ∑ q ∈ Ico a (a + i), ((if q % m = c then (1 : ℤ) else 0) - (if (q + 1) % m = c then 1 else 0))
      = (if a % m = c then 1 else 0) - (if (a + i) % m = c then 1 else 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, sum_Ico_succ_top (Nat.le_add_right a i), ih]
    ring

/-- **Corner law on the torus.** Fix a modulus `m` and a residue class `(a, b)`. Count the lower
left and upper right corners of a tile in this class with `1`, the lower right and upper left
corners with `-1`. The total over all tiles is the count for the board. Tiles whose side is a
multiple of `m` count `0`. -/
theorem corner_law (h : Rect W H S x y) (m a b : ℕ) :
    ∑ i ∈ S, ((if x i % m = a then (1 : ℤ) else 0) - (if (x i + i) % m = a then 1 else 0)) *
        ((if y i % m = b then 1 else 0) - (if (y i + i) % m = b then 1 else 0))
      = ((if 0 % m = a then 1 else 0) - (if W % m = a then 1 else 0)) *
        ((if 0 % m = b then 1 else 0) - (if H % m = b then 1 else 0)) := by
  have e := weighted h
    (fun q : ℕ => (if q % m = a then (1 : ℤ) else 0) - (if (q + 1) % m = a then 1 else 0))
    (fun q : ℕ => (if q % m = b then (1 : ℤ) else 0) - (if (q + 1) % m = b then 1 else 0))
  have r (n c : ℕ) : ∑ q ∈ range n,
      ((if q % m = c then (1 : ℤ) else 0) - (if (q + 1) % m = c then 1 else 0))
        = (if 0 % m = c then 1 else 0) - (if n % m = c then 1 else 0) := by
    have u := tele_class m c 0 n
    rw [Nat.zero_add, ← range_eq_Ico] at u
    exact u
  simp only [SquareParity.seg, tele_class] at e
  rw [r, r] at e
  exact e

/-- The corners of the tile `i` in the residue class `(1, 1)` modulo `4`: lower left and upper
right count `1`, lower right and upper left count `-1`. -/
def crn (x y : ℕ → ℕ) (i : ℕ) : ℤ :=
  ((if x i % 4 = 1 then 1 else 0) - (if (x i + i) % 4 = 1 then 1 else 0)) *
    ((if y i % 4 = 1 then 1 else 0) - (if (y i + i) % 4 = 1 then 1 else 0))

/-- The corners in the class `(1, 1)` cancel when the side of the board is `2` modulo `4`. -/
lemma corner_sum {n : ℕ} (h : Rect n n S x y) (hn : n % 4 = 2) : ∑ i ∈ S, crn x y i = 0 := by
  have e := corner_law h 4 1 1
  have z : ((if 0 % 4 = 1 then (1 : ℤ) else 0) - (if n % 4 = 1 then 1 else 0)) = 0 := by
    simp [hn]
  rw [z, zero_mul] at e
  exact e

lemma crn_nonneg (x y : ℕ → ℕ) (i : ℕ) (hi : i % 2 = 1 → (grp y i + grp x i) % 2 = 0)
    (h2 : i % 4 ≠ 2) : 0 ≤ crn x y i := by
  unfold crn
  unfold grp at hi
  split_ifs at hi ⊢ <;> first | (exfalso; omega) | norm_num

lemma crn_nonpos (x y : ℕ → ℕ) (i : ℕ) (hi : i % 2 = 1 → (grp y i + grp x i) % 2 = 1)
    (h2 : i % 4 ≠ 2) : crn x y i ≤ 0 := by
  unfold crn
  unfold grp at hi
  split_ifs at hi ⊢ <;> first | (exfalso; omega) | norm_num

lemma crn_same (x y : ℕ → ℕ) (t : ℕ) (tm : t % 4 = 2) (hy : y t % 4 = 1 ∨ y t % 4 = 3)
    (e : y t % 4 = x t % 4) : crn x y t = 1 := by
  unfold crn
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma crn_diff (x y : ℕ → ℕ) (t : ℕ) (tm : t % 4 = 2) (hy : y t % 4 = 1 ∨ y t % 4 = 3)
    (hx : x t % 4 = 1 ∨ x t % 4 = 3) (e : y t % 4 ≠ x t % 4) : crn x y t = -1 := by
  unfold crn
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- A square of side `n ≡ 2 (mod 4)` that is tiled by squares with distinct sides without a common
divisor has at least ten sides that are not multiples of four. -/
theorem ten_nonmult_four_two {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) (hn : n % 4 = 2) :
    10 ≤ (nonmult 4 S).card := by
  have lb : 8 + n % 2 ≤ #{i ∈ S | i % 2 = 1} := SquareParity.lowerBound h.toTiling hg
  have ar := area_mod_eight h
  rw [card_split]
  by_contra hc
  obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
  have nn : n * n = 8 * (2 * q * q + 2 * q) + 4 := by rw [hq]; ring
  have h8 : #{i ∈ S | i % 2 = 1} = 8 := by omega
  have h1 : #{i ∈ S | i % 4 = 2} = 1 := by omega
  obtain ⟨t, ht⟩ := card_eq_one.mp h1
  have tm := mem_filter.mp (ht ▸ mem_singleton_self t : t ∈ {i ∈ S | i % 4 = 2})
  have tm2 := tm.2
  obtain ⟨p0, p12, pat⟩ := pattern h hn ht h8
  obtain ⟨p0', p12', pat'⟩ := pattern h.swap hn ht h8
  have s := sum_groups (S := S) (y := y) sgn
  have s' := sum_groups (S := S) (y := x) sgn
  rw [s] at s'
  have m3 := sum_mod (S := S) (y := y) 3
  have m3' := sum_mod (S := S) (y := x) 3
  have c00 := cross_single (S := S) (x := x) (y := y) (r := 0) (r' := 0)
  have c22 := cross_single (S := S) (x := x) (y := y) (r := 2) (r' := 2)
  have c11 := cross_single (S := S) (x := x) (y := y) (r := 1) (r' := 1)
  have c33 := cross_single (S := S) (x := x) (y := y) (r := 3) (r' := 3)
  have c10 := cross_single (S := S) (x := x) (y := y) (r := 1) (r' := 0)
  have c32 := cross_single (S := S) (x := x) (y := y) (r := 3) (r' := 2)
  have c01 := cross_single (S := S) (x := x) (y := y) (r := 0) (r' := 1)
  have c23 := cross_single (S := S) (x := x) (y := y) (r := 2) (r' := 3)
  have cs := add_sum_erase S (crn x y) tm.1
  rw [corner_sum h hn] at cs
  have rest : ∀ i ∈ S.erase t, i % 4 ≠ 2 := by
    intro i hi e
    have : i ∈ ({i ∈ S | i % 4 = 2} : Finset ℕ) := mem_filter.mpr ⟨mem_of_mem_erase hi, e⟩
    rw [ht, mem_singleton] at this
    exact ne_of_mem_erase hi this
  have key : ((∀ i ∈ S, i % 2 = 1 → (grp y i + grp x i) % 2 = 0) ∧ y t % 4 = x t % 4) ∨
      ((∀ i ∈ S, i % 2 = 1 → (grp y i + grp x i) % 2 = 1) ∧ y t % 4 ≠ x t % 4) := by
    generalize ∑ i ∈ part S y 0, sgn i = a0 at *
    generalize ∑ i ∈ part S y 1, sgn i = a1 at *
    generalize ∑ i ∈ part S y 2, sgn i = a2 at *
    generalize ∑ i ∈ part S y 3, sgn i = a3 at *
    generalize ∑ i ∈ part S x 0, sgn i = b0 at *
    generalize ∑ i ∈ part S x 1, sgn i = b1 at *
    generalize ∑ i ∈ part S x 2, sgn i = b2 at *
    generalize ∑ i ∈ part S x 3, sgn i = b3 at *
    generalize #(part S y 0) = k0 at *
    generalize #(part S y 1) = k1 at *
    generalize #(part S y 2) = k2 at *
    generalize #(part S y 3) = k3 at *
    generalize #(part S x 0) = l0 at *
    generalize #(part S x 1) = l1 at *
    generalize #(part S x 2) = l2 at *
    generalize #(part S x 3) = l3 at *
    rcases p12 with ⟨hb, e1, e2⟩ | ⟨hb, e1, e2⟩ <;>
    rcases p12' with ⟨hb', e1', e2'⟩ | ⟨hb', e1', e2'⟩ <;>
    rcases pat with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases pat' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    first
    | (exfalso; omega)
    | (left
       refine ⟨fun i hi ho => ?_, by omega⟩
       have u := c11 rfl rfl (by omega) i hi ho
       have v := c33 rfl rfl (by omega) i hi ho
       have g1 := grp_lt y i
       have g2 := grp_lt x i
       omega)
    | (left
       refine ⟨fun i hi ho => ?_, by omega⟩
       have u := c00 rfl rfl (by omega) i hi ho
       have v := c22 rfl rfl (by omega) i hi ho
       have g1 := grp_lt y i
       have g2 := grp_lt x i
       omega)
    | (right
       refine ⟨fun i hi ho => ?_, by omega⟩
       have u := c10 rfl rfl (by omega) i hi ho
       have v := c32 rfl rfl (by omega) i hi ho
       have g1 := grp_lt y i
       have g2 := grp_lt x i
       omega)
    | (right
       refine ⟨fun i hi ho => ?_, by omega⟩
       have u := c01 rfl rfl (by omega) i hi ho
       have v := c23 rfl rfl (by omega) i hi ho
       have g1 := grp_lt y i
       have g2 := grp_lt x i
       omega)
  have hy : y t % 4 = 1 ∨ y t % 4 = 3 := by
    rcases p12 with ⟨hb, -, -⟩ | ⟨hb, -, -⟩
    · exact Or.inl hb
    · exact Or.inr hb
  have hx : x t % 4 = 1 ∨ x t % 4 = 3 := by
    rcases p12' with ⟨hb, -, -⟩ | ⟨hb, -, -⟩
    · exact Or.inl hb
    · exact Or.inr hb
  rcases key with ⟨par, e⟩ | ⟨par, e⟩
  · have ct := crn_same x y t tm.2 hy e
    have nonneg : 0 ≤ ∑ i ∈ S.erase t, crn x y i :=
      sum_nonneg fun i hi => crn_nonneg x y i (par i (mem_of_mem_erase hi)) (rest i hi)
    omega
  · have ct := crn_diff x y t tm.2 hy hx e
    have nonpos : ∑ i ∈ S.erase t, crn x y i ≤ 0 :=
      sum_nonpos fun i hi => crn_nonpos x y i (par i (mem_of_mem_erase hi)) (rest i hi)
    omega

/-! ### Odd side -/

/-- The class law modulo `4` when all sides are odd or multiples of four. -/
lemma sum_part1 (h : Rect W H S x y) (hS : ∀ i ∈ S, i % 2 = 1 ∨ i % 4 = 0) {r : ℕ} (hr : r < 4) :
    ∑ i ∈ part S y r, sgn i - ∑ i ∈ part S y ((r + 1) % 4), sgn i
      = (W : ℤ) * ((if H % 4 = (r + 1) % 4 then 1 else 0) - (if 0 % 4 = (r + 1) % 4 then 1 else 0)) := by
  have e := potential h (fun u : ℕ => if u % 4 = (r + 1) % 4 then (1 : ℤ) else 0)
  beta_reduce at e
  rw [sum_congr rfl fun i hi => term i (y i) r (hS i hi) hr, sum_sub_distrib] at e
  rw [← sum_filter, ← sum_filter] at e
  exact e

/-- Three groups with the same odd signed sum `a₁` and one group whose sum is `a₁ + 1` modulo `4`:
that group is empty. -/
lemma odd_count (a0 a1 a2 a3 : ℤ) (k0 k1 k2 k3 : ℕ)
    (m0 : 4 ∣ a0 - k0) (m1 : 4 ∣ a1 - k1) (m2 : 4 ∣ a2 - k2) (m3 : 4 ∣ a3 - k3)
    (c : (9 : ℤ) = k0 + k1 + k2 + k3) (e1 : a1 = a2) (e2 : a2 = a3) (ho : a1 % 2 = 1)
    (hb : 4 ∣ a0 - a1 - 1) (n12 : ¬ (k1 = 1 ∧ k2 = 1)) (n13 : ¬ (k1 = 1 ∧ k3 = 1))
    (n23 : ¬ (k2 = 1 ∧ k3 = 1)) : k0 = 0 := by
  subst e1 e2
  have hc : a1 % 4 = 1 ∨ a1 % 4 = 3 := by
    clear m0 m1 m2 m3 c n12 n13 n23 hb
    omega
  rcases hc with hc | hc
  · have r0 := res a0 2 k0 m0 (by clear m0 m1 m2 m3 c n12 n13 n23; omega)
    have r1 := res _ 1 k1 m1 hc
    have r2 := res _ 1 k2 m2 hc
    have r3 := res _ 1 k3 m3 hc
    clear m0 m1 m2 m3 hb hc ho
    omega
  · have r0 := res a0 0 k0 m0 (by clear m0 m1 m2 m3 c n12 n13 n23; omega)
    have r1 := res _ 3 k1 m1 hc
    have r2 := res _ 3 k2 m2 hc
    have r3 := res _ 3 k3 m3 hc
    clear m0 m1 m2 m3 hb hc ho
    omega

/-- Nine different odd sides whose signed sum is `3 n` or `-3 n` have squares of total more than
`n ^ 2`. -/
lemma cs_false {n : ℕ} (h : Rect n n S x y) (h9 : #{i ∈ S | i % 2 = 1} = 9)
    (hs : ∑ i ∈ S with i % 2 = 1, sgn i = -3 * n ∨ ∑ i ∈ S with i % 2 = 1, sgn i = 3 * n) :
    False := by
  have l1 : 3 * (n : ℤ) ≤ ∑ i ∈ S with i % 2 = 1, (i : ℤ) := by
    rcases hs with e | e
    · have : ∑ i ∈ S with i % 2 = 1, -sgn i ≤ ∑ i ∈ S with i % 2 = 1, (i : ℤ) :=
        sum_le_sum fun i _ => by unfold sgn; split_ifs <;> omega
      rw [sum_neg_distrib, e] at this
      linarith
    · have : ∑ i ∈ S with i % 2 = 1, sgn i ≤ ∑ i ∈ S with i % 2 = 1, (i : ℤ) :=
        sum_le_sum fun i _ => by unfold sgn; split_ifs <;> omega
      rw [e] at this
      linarith
  have ar : ∑ i ∈ S, (i : ℤ) ^ 2 = n * n := by exact_mod_cast h.area
  have l2 : ∑ i ∈ S with i % 2 = 1, (i : ℤ) ^ 2 ≤ n * n := by
    rw [← ar]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ S) fun i _ _ => sq_nonneg _
  have ex : ∑ i ∈ S with i % 2 = 1, (3 * (i : ℤ) - n) ^ 2
      = 9 * ∑ i ∈ S with i % 2 = 1, (i : ℤ) ^ 2 - 6 * n * ∑ i ∈ S with i % 2 = 1, (i : ℤ)
        + 9 * (n * n) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    have nine : (9 : ℤ) * (n * n) = ∑ i ∈ S with i % 2 = 1, ((n : ℤ) * n) := by
      rw [sum_const, h9]
      simp
    rw [nine, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have l3 : ∑ i ∈ S with i % 2 = 1, (3 * (i : ℤ) - n) ^ 2 ≤ 0 := by
    rw [ex]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) n) (sub_nonneg.mpr l1)]
  have l4 := (sum_eq_zero_iff_of_nonneg (s := {i ∈ S | i % 2 = 1})
    (f := fun i : ℕ => (3 * (i : ℤ) - n) ^ 2) fun i _ => sq_nonneg _).mp
    (le_antisymm l3 (sum_nonneg fun i _ => sq_nonneg _))
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by rw [h9]; norm_num : 1 < #{i ∈ S | i % 2 = 1})
  have ea := pow_eq_zero_iff (two_ne_zero) |>.mp (l4 a ha)
  have eb := pow_eq_zero_iff (two_ne_zero) |>.mp (l4 b hb)
  exact hab (by omega)

/-- In a square of odd side the odd sides are not nine if all other sides are multiples of four. -/
lemma not_nine {n : ℕ} (h : Rect n n S x y) (hn : n % 2 = 1)
    (hS : ∀ i ∈ S, i % 2 = 1 ∨ i % 4 = 0) (h9 : #{i ∈ S | i % 2 = 1} = 9) : False := by
  have e0 := sum_part1 h hS (r := 0) (by omega)
  have e1 := sum_part1 h hS (r := 1) (by omega)
  have e2 := sum_part1 h hS (r := 2) (by omega)
  have e3 := sum_part1 h hS (r := 3) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceMod] at e0 e1 e2 e3
  have m0 := sum_mod (S := S) (y := y) 0
  have m1 := sum_mod (S := S) (y := y) 1
  have m2 := sum_mod (S := S) (y := y) 2
  have m3 := sum_mod (S := S) (y := y) 3
  have c := sum_groups (S := S) (y := y) fun _ => 1
  have s := sum_groups (S := S) (y := y) sgn
  simp only [sum_const, nsmul_eq_mul, mul_one, h9] at c
  have a : (16 : ℤ) ∣ (n * n : ℕ) - (2 * ∑ i ∈ S with i % 2 = 1, sgn i - 9) := by
    have d := dvd_sum fun i hi => sq_mod i (hS i hi)
    rw [sum_sub_distrib, ← sum_filter, sum_sub_distrib, ← mul_sum] at d
    simp only [sum_const, nsmul_eq_mul, mul_one, h9] at d
    rw [← h.area]
    push_cast at d ⊢
    exact d
  have z0 : #(part S y 0) = 0 → ∑ i ∈ part S y 0, sgn i = 0 := fun u => by
    rw [card_eq_zero.mp u, sum_empty]
  have z3 : #(part S y 3) = 0 → ∑ i ∈ part S y 3, sgn i = 0 := fun u => by
    rw [card_eq_zero.mp u, sum_empty]
  have n01 := not_single (S := S) (y := y) (r := 0) (r' := 1) (by decide)
  have n02 := not_single (S := S) (y := y) (r := 0) (r' := 2) (by decide)
  have n12 := not_single (S := S) (y := y) (r := 1) (r' := 2) (by decide)
  have n13 := not_single (S := S) (y := y) (r := 1) (r' := 3) (by decide)
  have n23 := not_single (S := S) (y := y) (r := 2) (r' := 3) (by decide)
  refine cs_false h h9 ?_
  rw [s] at a ⊢
  have hq : n = 4 * (n / 4) + 1 ∨ n = 4 * (n / 4) + 3 := by omega
  generalize n / 4 = q at hq
  generalize ∑ i ∈ part S y 0, sgn i = a0 at *
  generalize ∑ i ∈ part S y 1, sgn i = a1 at *
  generalize ∑ i ∈ part S y 2, sgn i = a2 at *
  generalize ∑ i ∈ part S y 3, sgn i = a3 at *
  generalize #(part S y 0) = k0 at *
  generalize #(part S y 1) = k1 at *
  generalize #(part S y 2) = k2 at *
  generalize #(part S y 3) = k3 at *
  push_cast at c
  clear s
  rcases hq with hq | hq
  · have hn4 : n % 4 = 1 := by omega
    have nn : n * n = 16 * (q * q) + 8 * q + 1 := by rw [hq]; ring
    generalize n * n = A at *
    generalize q * q = B at *
    subst nn
    simp [hn4] at e0 e1 e2 e3
    have f1 : a1 = a2 := by omega
    have f2 : a2 = a3 := by omega
    have k := odd_count a0 a1 a2 a3 k0 k1 k2 k3 m0 m1 m2 m3 c f1 f2
      (by clear m0 m1 m2 m3 c n01 n02 n12 n13 n23 z0 z3; omega)
      (by clear m0 m1 m2 m3 c n01 n02 n12 n13 n23 z0 z3 a; omega)
      (fun u => n12 u.1 u.2 f1) (fun u => n13 u.1 u.2 (f1.trans f2)) (fun u => n23 u.1 u.2 f2)
    have := z0 k
    left
    clear m0 m1 m2 m3 c n01 n02 n12 n13 n23 z0 z3 a
    omega
  · have hn4 : n % 4 = 3 := by omega
    have nn : n * n = 16 * (q * q) + 24 * q + 9 := by rw [hq]; ring
    generalize n * n = A at *
    generalize q * q = B at *
    subst nn
    simp [hn4] at e0 e1 e2 e3
    have f1 : a0 = a1 := by omega
    have f2 : a1 = a2 := by omega
    have k := odd_count a3 a0 a1 a2 k3 k0 k1 k2 m3 m0 m1 m2 (by rw [c]; ring) f1 f2
      (by clear m0 m1 m2 m3 c n01 n02 n12 n13 n23 z0 z3; omega)
      (by clear m0 m1 m2 m3 c n01 n02 n12 n13 n23 z0 z3 a; omega)
      (fun u => n01 u.1 u.2 f1) (fun u => n02 u.1 u.2 (f1.trans f2)) (fun u => n12 u.1 u.2 f2)
    have := z3 k
    right
    clear m0 m1 m2 m3 c n01 n02 n12 n13 n23 z0 z3 a
    omega

/-- **Ten nonmultiples of four.** A square that is tiled by squares with distinct sides without a
common divisor has at least ten sides that are not multiples of four. -/
theorem ten_nonmult_four_square {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) :
    10 ≤ (nonmult 4 S).card := by
  by_cases h4 : 4 ∣ n
  · exact ten_nonmult_four h hg h4 h4
  by_cases h2 : n % 4 = 2
  · exact ten_nonmult_four_two h hg h2
  have lb : 8 + n % 2 ≤ #{i ∈ S | i % 2 = 1} := SquareParity.lowerBound h.toTiling hg
  rw [card_split]
  by_contra hc
  have h9 : #{i ∈ S | i % 2 = 1} = 9 := by omega
  have h0 : #{i ∈ S | i % 4 = 2} = 0 := by omega
  refine not_nine h (by omega) (fun i hi => ?_) h9
  have : ¬ i % 4 = 2 := filter_eq_empty_iff.mp (card_eq_zero.mp h0) hi
  omega

/-- **Nine deletions.** Deleting at most nine tiles from a square that is tiled by at least two
squares with distinct sides never multiplies the gcd of the sides by a multiple of four. -/
theorem delete_nine_not_four {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 9) :
    ¬ 4 * S.gcd id ∣ (S \ D).gcd id := by
  have gpos := gcd_pos h
  obtain ⟨W', H', S', D', x', y', h', hg', hW, hH, -, hD', e, -⟩ := transfer h D
  have hWH : W' = H' := Nat.eq_of_mul_eq_mul_left gpos (hW.symm.trans hH)
  subst hWH
  intro hdvd
  rw [e, mul_comm 4] at hdvd
  have hp : 4 ∣ (S' \ D').gcd id := (Nat.mul_dvd_mul_iff_left gpos).mp hdvd
  have h10 := ten_nonmult_four_square h' hg'
  have sub : nonmult 4 S' ⊆ D' := by
    intro i hi
    obtain ⟨hiS, hni⟩ := mem_filter.mp hi
    by_contra hiD
    exact hni (hp.trans (Finset.gcd_dvd (f := id) (mem_sdiff.mpr ⟨hiS, hiD⟩)))
  have := card_le_card sub
  omega

end TileGcd

