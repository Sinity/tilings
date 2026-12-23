module

public import MoreTilings.Strip
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import SquareTilings.Bounds
import Mathlib.Tactic

/-!
# Squares at real positions

The square of side `n` is the closed square with lower left corner `(x n, y n)`, where `x n` and
`y n` are real numbers.

* `rounding`: if different squares with integer sides tile a region that consists of closed unit
  cells, then they tile it also after all coordinates of corners are rounded up. The cell with the
  corner `(u, v)` belongs to the square that contains the points `(u + t, v + t)` for small `t > 0`.
* `sum_sq_le`: the areas of different squares without overlap in a rectangle.
-/

@[expose] public section

namespace RealPositions

open Set Filter Topology

/-- The closed square of side `n` at `(x n, y n)`. -/
def square (x y : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) := Icc (x n) (x n + n) ×ˢ Icc (y n) (y n + n)

/-- The union of the closed unit cells with lower left corner `(u, v)`, where `R u v` holds. -/
def region (R : ℤ → ℤ → Prop) : Set (ℝ × ℝ) :=
  {p | ∃ u v : ℤ, R u v ∧ p ∈ Icc (u : ℝ) (u + 1) ×ˢ Icc (v : ℝ) (v + 1)}

/-- The squares with sides in `S` have no common interior points. -/
def Apart (S : Set ℕ) (x y : ℕ → ℝ) : Prop :=
  S.Pairwise fun m n ↦ Disjoint (interior (square x y m)) (interior (square x y n))

/-- One closed square of each side in `S` tiles the set `A`: together they are `A`, and their
interiors are disjoint. -/
def Tiles (A : Set (ℝ × ℝ)) (S : Set ℕ) (x y : ℕ → ℝ) : Prop :=
  0 ∉ S ∧ ⋃ n ∈ S, square x y n = A ∧ Apart S x y

variable {R : ℤ → ℤ → Prop} {S : Set ℕ} {x y : ℕ → ℝ}

lemma interior_square (n : ℕ) :
    interior (square x y n) = Ioo (x n) (x n + n) ×ˢ Ioo (y n) (y n + n) := by
  rw [square, interior_prod_eq, interior_Icc, interior_Icc]

lemma Apart.eq (h : Apart S x y) {m n : ℕ} (hm : m ∈ S) (hn : n ∈ S) {p : ℝ × ℝ}
    (h1 : p ∈ interior (square x y m)) (h2 : p ∈ interior (square x y n)) : m = n := by
  by_contra hne
  exact disjoint_left.mp (h hm hn hne) h1 h2

/-- An interval of length at least 1 that contains `t` has a multiple of `1/2` in its interior, not
far from `t`. -/
lemma exists_half {a t : ℝ} {n : ℕ} (hn : 1 ≤ n) (h1 : a ≤ t) (h2 : t ≤ a + n) :
    ∃ k : ℤ, (k : ℝ) / 2 ∈ Ioo a (a + n) ∧ k ∈ Icc ⌊2 * t - 2⌋ ⌊2 * t + 2⌋ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 := Int.floor_le (2 * max a (t - 1))
  have e2 := Int.lt_floor_add_one (2 * max a (t - 1))
  have e3 := le_max_left a (t - 1)
  have e4 := le_max_right a (t - 1)
  have e5 : max a (t - 1) ≤ t := max_le h1 (by linarith)
  have e6 : max a (t - 1) ≤ a + n - 1 := max_le (by linarith) (by linarith)
  refine ⟨⌊2 * max a (t - 1)⌋ + 1, ⟨?_, ?_⟩, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · have h3 : ⌊2 * t - 2⌋ ≤ ⌊2 * max a (t - 1)⌋ := Int.floor_mono (by linarith)
    omega
  · rw [Int.le_floor]
    push_cast
    linarith

/-- Only finitely many of the squares meet a bounded set. -/
lemma finite_near (h0 : 0 ∉ S) (h : Apart S x y) (a b : ℝ) :
    {n ∈ S | ∃ t ∈ Ioo (0 : ℝ) 1, (a + t, b + t) ∈ square x y n}.Finite := by
  classical
  let F : Set (ℤ × ℤ) := Icc ⌊2 * a - 2⌋ ⌊2 * a + 4⌋ ×ˢ Icc ⌊2 * b - 2⌋ ⌊2 * b + 4⌋
  have hF : F.Finite := (finite_Icc _ _).prod (finite_Icc _ _)
  have key : ∀ n ∈ {n ∈ S | ∃ t ∈ Ioo (0 : ℝ) 1, (a + t, b + t) ∈ square x y n},
      ∃ k ∈ F, ((k.1 : ℝ) / 2, (k.2 : ℝ) / 2) ∈ interior (square x y n) := by
    rintro n ⟨hn, t, ht, h1, h2⟩
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun e ↦ h0 (e ▸ hn)
    obtain ⟨k, hk, hk'⟩ := exists_half hn1 h1.1 h1.2
    obtain ⟨l, hl, hl'⟩ := exists_half hn1 h2.1 h2.2
    refine ⟨(k, l), ⟨⟨(Int.floor_mono ?_).trans hk'.1, hk'.2.trans (Int.floor_mono ?_)⟩,
      (Int.floor_mono ?_).trans hl'.1, hl'.2.trans (Int.floor_mono ?_)⟩, ?_⟩
    any_goals dsimp only; linarith [ht.1, ht.2]
    rw [interior_square]
    exact ⟨hk, hl⟩
  choose! f hf hf' using key
  refine Set.Finite.of_finite_image (hF.subset (image_subset_iff.mpr hf)) fun m hm n hn e ↦ ?_
  exact h.eq hm.1 hn.1 (hf' m hm) (e ▸ hf' n hn)

/-- A closed square that contains `(a + t, b + t)` for arbitrarily small `t > 0` contains `(a, b)`,
and not on its right or upper side. -/
lemma mem_of_frequently {n : ℕ} {a b : ℝ}
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), (a + t, b + t) ∈ square x y n) :
    (x n ≤ a ∧ a < x n + n) ∧ (y n ≤ b ∧ b < y n + n) := by
  have low {c d : ℝ} (hc : ∃ᶠ t in 𝓝[>] (0 : ℝ), c ≤ d + t) : c ≤ d := by
    by_contra hlt
    refine hc ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < c - d by linarith)] with t ht
    linarith [ht.2]
  obtain ⟨t, ⟨h1, h2⟩, ht : 0 < t⟩ := (h.and_eventually self_mem_nhdsWithin).exists
  exact ⟨⟨low (h.mono fun t ht ↦ ht.1.1), by have := h1.2; dsimp only at this; linarith⟩,
    low (h.mono fun t ht ↦ ht.2.1), by have := h2.2; dsimp only at this; linarith⟩

/-- **Rounding.** -/
theorem rounding (h : Tiles (region R) S x y) (u v : ℤ) :
    (R u v → ∃! n : ℕ, n ∈ S ∧ (⌈x n⌉ ≤ u ∧ u < ⌈x n⌉ + n) ∧ (⌈y n⌉ ≤ v ∧ v < ⌈y n⌉ + n)) ∧
      ∀ n ∈ S, (⌈x n⌉ ≤ u ∧ u < ⌈x n⌉ + n) ∧ (⌈y n⌉ ≤ v ∧ v < ⌈y n⌉ + n) → R u v := by
  obtain ⟨h0, hc, hd⟩ := h
  have up {a : ℝ} {n : ℕ} {u : ℤ} : (⌈a⌉ ≤ u ∧ u < ⌈a⌉ + n) ↔ (a ≤ u ∧ (u : ℝ) < a + n) := by
    refine and_congr Int.ceil_le ?_
    rw [← sub_lt_iff_lt_add, Int.lt_ceil, ← sub_lt_iff_lt_add]
    push_cast
    rfl
  simp only [up]
  -- A point just above the corner that lies in the square.
  have room {n : ℕ} (hn : (x n ≤ u ∧ (u : ℝ) < x n + n) ∧ (y n ≤ v ∧ (v : ℝ) < y n + n)) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ((u : ℝ) + t, (v : ℝ) + t) ∈ interior (square x y n) := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < x n + n - u by linarith [hn.1.2]),
      Ioo_mem_nhdsGT (show 0 < y n + n - v by linarith [hn.2.2])] with t h1 h2
    rw [interior_square]
    exact ⟨⟨by dsimp only; linarith [hn.1.1, h1.1], by dsimp only; linarith [h1.2]⟩,
      by dsimp only; linarith [hn.2.1, h2.1], by dsimp only; linarith [h2.2]⟩
  refine ⟨fun huv ↦ ?_, fun n hn h1 ↦ ?_⟩
  · have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ n ∈ {n ∈ S | ∃ t ∈ Ioo (0 : ℝ) 1,
        ((u : ℝ) + t, (v : ℝ) + t) ∈ square x y n}, ((u : ℝ) + t, (v : ℝ) + t) ∈ square x y n := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have hp : ((u : ℝ) + t, (v : ℝ) + t) ∈ region R :=
        ⟨u, v, huv, ⟨by dsimp only; linarith [ht.1], by dsimp only; linarith [ht.2]⟩,
          by dsimp only; linarith [ht.1], by dsimp only; linarith [ht.2]⟩
      rw [← hc] at hp
      obtain ⟨n, hn, hp⟩ := mem_iUnion₂.mp hp
      exact ⟨n, ⟨hn, t, ht, hp⟩, hp⟩
    obtain ⟨n, hn, hfr⟩ : ∃ n ∈ {n ∈ S | ∃ t ∈ Ioo (0 : ℝ) 1,
        ((u : ℝ) + t, (v : ℝ) + t) ∈ square x y n},
        ∃ᶠ t in 𝓝[>] (0 : ℝ), ((u : ℝ) + t, (v : ℝ) + t) ∈ square x y n := by
      by_contra hno
      have hall : ∀ n ∈ {n ∈ S | ∃ t ∈ Ioo (0 : ℝ) 1, ((u : ℝ) + t, (v : ℝ) + t) ∈ square x y n},
          ∀ᶠ t in 𝓝[>] (0 : ℝ), ((u : ℝ) + t, (v : ℝ) + t) ∉ square x y n := fun n hn ↦ by
        by_contra hf
        exact hno ⟨n, hn, hf⟩
      obtain ⟨t, ⟨n, hn, h1⟩, h2⟩ :=
        (hev.and ((eventually_all_finite (finite_near h0 hd u v)).mpr hall)).exists
      exact h2 n hn h1
    have h1 := mem_of_frequently hfr
    refine ⟨n, ⟨hn.1, h1⟩, fun m ⟨hm, h2⟩ ↦ ?_⟩
    obtain ⟨t, h3, h4⟩ := ((room h1).and (room h2)).exists
    exact hd.eq hm hn.1 h4 h3
  · obtain ⟨t, h2, h3⟩ := ((room h1).and (Ioo_mem_nhdsGT one_pos)).exists
    have hp : ((u : ℝ) + t, (v : ℝ) + t) ∈ region R :=
      hc ▸ mem_iUnion₂.mpr ⟨n, hn, interior_subset h2⟩
    obtain ⟨u', v', h4, h5, h6⟩ := hp
    dsimp only at h5 h6
    have cell {a a' : ℤ} (h : (a : ℝ) + t ∈ Icc (a' : ℝ) (a' + 1)) : a = a' := by
      have e1 : (a' : ℝ) < a + 1 := by linarith [h.1, h3.2]
      have e2 : (a : ℝ) < a' + 1 := by linarith [h.2, h3.1]
      have e1 : a' < a + 1 := by exact_mod_cast e1
      have e2 : a < a' + 1 := by exact_mod_cast e2
      omega
    rwa [cell h5, cell h6]

/-- A tiling at integer positions is a tiling by closed squares. -/
theorem tiles_of_cells {x y : ℕ → ℤ} (h0 : 0 ∉ S) (h : ∀ u v : ℤ,
    (R u v → ∃! n : ℕ, n ∈ S ∧ (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n)) ∧
      ∀ n ∈ S, (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n) → R u v) :
    Tiles (region R) S (fun n ↦ x n) fun n ↦ y n := by
  refine ⟨h0, ?_, fun m hm n hn hne ↦ disjoint_left.mpr fun p h1 h2 ↦ hne ?_⟩
  · ext p
    simp only [mem_iUnion₂]
    constructor
    · rintro ⟨n, hn, h1, h2⟩
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun e ↦ h0 (e ▸ hn)
      -- The cell of a point on the right side is the last one.
      have cell {a : ℤ} {t : ℝ} (ht : t ∈ Icc (a : ℝ) (a + n)) :
          ∃ u : ℤ, (a ≤ u ∧ u < a + n) ∧ t ∈ Icc (u : ℝ) (u + 1) := by
        by_cases hlt : t < a + n
        · refine ⟨⌊t⌋, ⟨Int.le_floor.mpr ht.1, Int.floor_lt.mpr (by push_cast; linarith)⟩,
            Int.floor_le t, (Int.lt_floor_add_one t).le⟩
        · refine ⟨a + n - 1, ⟨by omega, by omega⟩, ?_, ?_⟩ <;> push_cast <;> linarith [ht.2]
      obtain ⟨u, hu, hu'⟩ := cell h1
      obtain ⟨v, hv, hv'⟩ := cell h2
      exact ⟨u, v, (h u v).2 n hn ⟨hu, hv⟩, hu', hv'⟩
    · rintro ⟨u, v, huv, h1, h2⟩
      obtain ⟨n, ⟨hn, ⟨a1, a2⟩, a3, a4⟩, -⟩ := (h u v).1 huv
      have b1 : (x n : ℝ) ≤ u := by exact_mod_cast a1
      have b2 : (u : ℝ) + 1 ≤ x n + n := by exact_mod_cast (show u + 1 ≤ x n + n by omega)
      have b3 : (y n : ℝ) ≤ v := by exact_mod_cast a3
      have b4 : (v : ℝ) + 1 ≤ y n + n := by exact_mod_cast (show v + 1 ≤ y n + n by omega)
      exact ⟨n, hn, ⟨b1.trans h1.1, h1.2.trans b2⟩, b3.trans h2.1, h2.2.trans b4⟩
  · rw [interior_square] at h1 h2
    have cell {a : ℤ} {n : ℕ} {t : ℝ} (ht : t ∈ Ioo (a : ℝ) (a + n)) :
        a ≤ ⌊t⌋ ∧ ⌊t⌋ < a + n :=
      ⟨Int.le_floor.mpr ht.1.le, Int.floor_lt.mpr (by push_cast; exact ht.2)⟩
    have hc := h ⌊p.1⌋ ⌊p.2⌋
    have e1 := And.intro (cell h1.1) (cell h1.2)
    have e2 := And.intro (cell h2.1) (cell h2.2)
    exact (hc.1 (hc.2 m hm e1)).unique ⟨hm, e1⟩ ⟨hn, e2⟩

/-- The region enlarged by the factor `c` consists of the cells `(u, v)` with `R (u / c) (v / c)`. -/
theorem region_scale {c : ℕ} (hc : 1 ≤ c) :
    region (fun u v ↦ R (u / c) (v / c)) =
      {p : ℝ × ℝ | ∃ q ∈ region R, p = ((c : ℝ) * q.1, (c : ℝ) * q.2)} := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  ext p
  constructor
  · rintro ⟨u, v, huv, h1, h2⟩
    have cell {u : ℤ} {t : ℝ} (ht : t ∈ Icc (u : ℝ) (u + 1)) :
        t / c ∈ Icc ((u / c : ℤ) : ℝ) ((u / c : ℤ) + 1) := by
      have e1 : (u / c) * c ≤ u := Int.ediv_mul_le u hc0.ne'
      have e2 : u + 1 ≤ (u / c + 1) * c := Int.lt_ediv_add_one_mul_self u hc0
      have e1 : ((u / c : ℤ) : ℝ) * c ≤ u := by exact_mod_cast e1
      have e2 : (u : ℝ) + 1 ≤ ((u / c : ℤ) + 1) * c := by exact_mod_cast e2
      exact ⟨(le_div_iff₀ hcr).mpr (e1.trans ht.1), (div_le_iff₀ hcr).mpr (ht.2.trans e2)⟩
    refine ⟨(p.1 / c, p.2 / c), ⟨_, _, huv, cell h1, cell h2⟩, ?_⟩
    ext <;> dsimp only <;> field_simp
  · rintro ⟨q, ⟨u, v, huv, h1, h2⟩, rfl⟩
    have cell {u : ℤ} {t : ℝ} (ht : t ∈ Icc (u : ℝ) (u + 1)) :
        ∃ w : ℤ, w / c = u ∧ (c : ℝ) * t ∈ Icc (w : ℝ) (w + 1) := by
      have e1 : (u : ℝ) * c ≤ c * t := by nlinarith [ht.1]
      have e2 : (c : ℝ) * t ≤ (u + 1) * c := by nlinarith [ht.2]
      by_cases hlt : (c : ℝ) * t < (u + 1) * c
      · refine ⟨⌊(c : ℝ) * t⌋, ?_, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
        rw [Int.ediv_eq_iff_of_pos hc0]
        exact ⟨Int.le_floor.mpr (by push_cast; exact e1),
          Int.floor_lt.mpr (by push_cast; linarith)⟩
      · refine ⟨(u + 1) * c - 1, ?_, ?_, ?_⟩
        · rw [Int.ediv_eq_iff_of_pos hc0]
          constructor <;> nlinarith
        · push_cast
          linarith
        · push_cast
          linarith
    obtain ⟨a, rfl, ha⟩ := cell h1
    obtain ⟨b, rfl, hb⟩ := cell h2
    exact ⟨a, b, huv, ha, hb⟩

/-- Squares without common interior points in a rectangle: the sum of their areas is at most the
area of the rectangle. -/
theorem sum_sq_le {T : Finset ℕ} (h : Apart (T : Set ℕ) x y) {a b w l : ℝ} (hw : 0 ≤ w)
    (hl : 0 ≤ l) (hin : ∀ i ∈ T, square x y i ⊆ Icc a (a + w) ×ˢ Icc b (b + l)) :
    ∑ i ∈ T, (i : ℝ) ^ 2 ≤ w * l := by
  open MeasureTheory in
  have hm := measure_biUnion_finset (μ := (volume : Measure (ℝ × ℝ))) h
    fun i _ ↦ isOpen_interior.measurableSet
  have hsub : ⋃ i ∈ T, interior (square x y i) ⊆ Icc a (a + w) ×ˢ Icc b (b + l) :=
    iUnion₂_subset fun i hi ↦ interior_subset.trans (hin i hi)
  have h1 := MeasureTheory.measure_mono (μ := (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)))
    hsub
  rw [hm, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul hw] at h1
  have h2 (i : ℕ) : (MeasureTheory.volume.prod MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
      (interior (square x y i)) = ENNReal.ofReal ((i : ℝ) ^ 2) := by
    rw [interior_square, MeasureTheory.Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul i.cast_nonneg, sq]
  rw [Finset.sum_congr rfl fun i _ ↦ h2 i,
    ← ENNReal.ofReal_sum_of_nonneg (s := T) (f := fun i : ℕ ↦ (i : ℝ) ^ 2)
      fun i _ ↦ sq_nonneg (i : ℝ)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hw hl)).mp h1

/-- A rectangle with sides `w` and `l` that contains such squares of sides `1, …, n` has perimeter
at least `2 n ^ (3 / 2)`. -/
theorem perimeter {n : ℕ} (hn : 1 ≤ n) (h : Apart (Icc 1 n) x y) {a b w l : ℝ}
    (hin : ∀ i ∈ Icc 1 n, square x y i ⊆ Icc a (a + w) ×ˢ Icc b (b + l)) :
    2 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * (w + l) := by
  have h1 := hin 1 ⟨le_rfl, hn⟩ (show (x 1, y 1) ∈ square x y 1 by simp [square])
  have hw : 0 ≤ w := by linarith [h1.1.1, h1.1.2]
  have hl : 0 ≤ l := by linarith [h1.2.1, h1.2.2]
  have h2 := sum_sq_le (T := Finset.Icc 1 n) (by simpa using h) hw hl (by simpa using hin)
  have h3 : (n : ℝ) ^ 3 < 3 * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2 := by
    exact_mod_cast SquareTilings.cube_lt_sum_sq hn
  have h4 : (n : ℝ) ^ 3 ≤ (w + l) ^ 2 := by nlinarith [sq_nonneg (w - l), mul_nonneg hw hl]
  have h5 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ w + l := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).1 ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul (Nat.cast_nonneg n),
      show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h4
  linarith

end RealPositions
