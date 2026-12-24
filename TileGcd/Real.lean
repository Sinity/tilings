module

public import TileGcd.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

@[expose] public section

/-!
# Dissections with real coordinates

A dissection of a rectangle with real sides into squares with different real sides becomes
an instance of `Rect` after scaling (`exists_rect`).

The proof of commensurability is a version of A. Kanel-Belov's, published in Feshchenko,
Radchenko, Radzivilovsky, Tantsiura, *Dissecting brick into bars*, arXiv:0809.1883, Section 3.
Let `f` be a `ℚ`-linear map from `ℝ` to `ℚ` that is zero
at the width `W`. Move every coordinate `a` to `a + t * f a`. For small `t` the order of the
finitely many coordinates stays, so the tiles are still disjoint squares in a rectangle, with
sides `s + t * f s` and `W`, `H + t * f H`. Comparing areas for `t` and `-t` gives
`∑ (f s) ^ 2 ≤ 0`. So `f` is zero at every side, and hence every side is a rational
multiple of `W`. When all sides are integers, rounding the coordinates down keeps the tiles
apart.
-/

namespace TileGcd
open Finset

/-- Squares of sides `s i` at `(x i, y i)`, inside a `W × H` rectangle and separated in pairs. -/
structure Packed {ι : Type*} (S : Finset ι) (s x y : ι → ℝ) (W H : ℝ) : Prop where
  fits : ∀ i ∈ S, (0 ≤ x i ∧ x i + s i ≤ W) ∧ (0 ≤ y i ∧ y i + s i ≤ H)
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    x i + s i ≤ x j ∨ x j + s j ≤ x i ∨ y i + s i ≤ y j ∨ y j + s j ≤ y i

variable {ι : Type*} {S : Finset ι} {s x y : ι → ℝ} {W H : ℝ}

open MeasureTheory in
theorem Packed.area_le (h : Packed S s x y W H) (hs : ∀ i ∈ S, 0 ≤ s i) (hW : 0 ≤ W)
    (hH : 0 ≤ H) : ∑ i ∈ S, s i ^ 2 ≤ W * H := by
  let Q (i : ι) : Set (ℝ × ℝ) := Set.Ico (x i) (x i + s i) ×ˢ Set.Ico (y i) (y i + s i)
  have vol (a b c d : ℝ) (hc : 0 ≤ c) :
      volume (Set.Ico a (a + c) ×ˢ Set.Ico b (b + d)) = ENNReal.ofReal (c * d) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      add_sub_cancel_left, add_sub_cancel_left, ENNReal.ofReal_mul hc]
  have hdis : (S : Set ι).PairwiseDisjoint Q := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr ?_
    rintro ⟨u, v⟩ ⟨⟨h1, h2⟩, h3, h4⟩ ⟨⟨h5, h6⟩, h7, h8⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8
    rcases h.apart i hi j hj hij with h | h | h | h <;> linarith
  have hsub : ⋃ i ∈ S, Q i ⊆ Set.Ico 0 (0 + W) ×ˢ Set.Ico 0 (0 + H) := by
    refine Set.iUnion₂_subset fun i hi => ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.fits i hi
    exact Set.prod_mono (Set.Ico_subset_Ico h1 (by linarith)) (Set.Ico_subset_Ico h3 (by linarith))
  have h1 := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdis fun i _ => measurableSet_Ico.prod measurableSet_Ico,
    vol _ _ _ _ hW, sum_congr rfl fun i hi => vol _ _ _ _ (hs i hi),
    ← ENNReal.ofReal_sum_of_nonneg fun i hi => mul_self_nonneg _,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW hH)] at h1
  simpa [sq] using h1

/-- An additive function that is zero at `W` is zero at every side. -/
theorem Packed.map_side (h : Packed S s x y W H) (hs : ∀ i ∈ S, 0 < s i) (hW : 0 < W)
    (hH : 0 < H) (area : ∑ i ∈ S, s i ^ 2 = W * H) (f : ℝ →+ ℝ) (hf : f W = 0) :
    ∀ i ∈ S, f (s i) = 0 := by
  -- for small `t` the moved coordinates keep their order
  have keep {a b : ℝ} (hab : a ≤ b) : ∀ᶠ t in nhds (0 : ℝ), a + t * f a ≤ b + t * f b := by
    rcases hab.eq_or_lt with rfl | hab
    · exact .of_forall fun t => le_rfl
    · have h1 : Filter.Tendsto (fun t => a + t * f a) (nhds 0) (nhds a) := by
        have : Continuous fun t : ℝ => a + t * f a := by fun_prop
        simpa using this.tendsto 0
      have h2 : Filter.Tendsto (fun t => b + t * f b) (nhds 0) (nhds b) := by
        have : Continuous fun t : ℝ => b + t * f b := by fun_prop
        simpa using this.tendsto 0
      exact (h1.eventually_lt h2 hab).mono fun t ht => ht.le
  have move (t a b : ℝ) : a + t * f a + (b + t * f b) = a + b + t * f (a + b) := by
    rw [map_add]
    ring
  have hfits : ∀ᶠ t in nhds (0 : ℝ), ∀ i ∈ S,
      ((0 ≤ x i + t * f (x i) ∧ x i + t * f (x i) + (s i + t * f (s i)) ≤ W + t * f W) ∧
        (0 ≤ y i + t * f (y i) ∧ y i + t * f (y i) + (s i + t * f (s i)) ≤ H + t * f H)) ∧
      0 ≤ s i + t * f (s i) := by
    refine (Filter.eventually_all_finset S).mpr fun i hi => ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.fits i hi
    simp only [move]
    have zero {a : ℝ} (ha : 0 ≤ a) : ∀ᶠ t in nhds (0 : ℝ), 0 ≤ a + t * f a := by
      simpa using keep ha
    exact (((zero h1).and (keep h2)).and ((zero h3).and (keep h4))).and (zero (hs i hi).le)
  have hapart : ∀ᶠ t in nhds (0 : ℝ), ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      x i + t * f (x i) + (s i + t * f (s i)) ≤ x j + t * f (x j) ∨
      x j + t * f (x j) + (s j + t * f (s j)) ≤ x i + t * f (x i) ∨
      y i + t * f (y i) + (s i + t * f (s i)) ≤ y j + t * f (y j) ∨
      y j + t * f (y j) + (s j + t * f (s j)) ≤ y i + t * f (y i) := by
    refine (Filter.eventually_all_finset S).mpr fun i hi =>
      (Filter.eventually_all_finset S).mpr fun j hj => ?_
    by_cases hij : i = j
    · exact .of_forall fun t h => absurd hij h
    simp only [move]
    rcases h.apart i hi j hj hij with h | h | h | h
    · exact (keep h).mono fun t ht _ => Or.inl ht
    · exact (keep h).mono fun t ht _ => Or.inr (Or.inl ht)
    · exact (keep h).mono fun t ht _ => Or.inr (Or.inr (Or.inl ht))
    · exact (keep h).mono fun t ht _ => Or.inr (Or.inr (Or.inr ht))
  have harea : ∀ᶠ t in nhds (0 : ℝ),
      t * (2 * ∑ i ∈ S, s i * f (s i) - W * f H) + t ^ 2 * ∑ i ∈ S, f (s i) ^ 2 ≤ 0 := by
    have hpos : ∀ᶠ t in nhds (0 : ℝ), 0 ≤ H + t * f H := by simpa using keep hH.le
    filter_upwards [hfits, hapart, hpos] with t h1 h2 h3
    have h4 := Packed.area_le ⟨fun i hi => (h1 i hi).1, h2⟩ (fun i hi => (h1 i hi).2)
      (by simpa [hf] using hW.le) h3
    have h5 : ∑ i ∈ S, (s i + t * f (s i)) ^ 2 =
        W * H + 2 * t * ∑ i ∈ S, s i * f (s i) + t ^ 2 * ∑ i ∈ S, f (s i) ^ 2 := by
      rw [← area, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h5, hf] at h4
    linarith
  have hneg : ∀ᶠ t in nhds (0 : ℝ),
      -t * (2 * ∑ i ∈ S, s i * f (s i) - W * f H) + (-t) ^ 2 * ∑ i ∈ S, f (s i) ^ 2 ≤ 0 :=
    (show Filter.Tendsto (fun t : ℝ => -t) (nhds 0) (nhds 0) by
      simpa using (continuous_neg (G := ℝ)).tendsto 0).eventually harea
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (harea.and hneg)
  obtain ⟨h1, h2⟩ := hball (show dist (ε / 2) 0 < ε by
    rw [Real.dist_0_eq_abs, abs_of_pos (by linarith)]
    linarith)
  have h3 : ∑ i ∈ S, f (s i) ^ 2 ≤ 0 := by
    have h4 : 0 < (ε / 2) ^ 2 := by positivity
    by_contra! h5
    have := mul_pos h4 h5
    linarith
  intro i hi
  exact pow_eq_zero_iff two_ne_zero |>.mp
    ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (f (s i))).mp
      (h3.antisymm (sum_nonneg fun i _ => sq_nonneg _)) i hi)

/-- **Commensurability.** Every side is a rational multiple of the width. -/
theorem Packed.rational (h : Packed S s x y W H) (hs : ∀ i ∈ S, 0 < s i) (hW : 0 < W)
    (hH : 0 < H) (area : ∑ i ∈ S, s i ^ 2 = W * H) : ∀ i ∈ S, ∃ r : ℚ, s i = r * W := by
  intro i hi
  by_contra hr
  have h1 : s i ∉ Submodule.span ℚ {W} := by
    intro h2
    obtain ⟨r, h3⟩ := Submodule.mem_span_singleton.mp h2
    exact hr ⟨r, by rw [← h3, Rat.smul_def]⟩
  obtain ⟨f, h2, h3⟩ := Submodule.exists_le_ker_of_notMem h1
  have h4 : f W = 0 := h3 (Submodule.mem_span_singleton_self W)
  have h5 := h.map_side hs hW hH area
    ((Rat.castHom ℝ).toAddMonoidHom.comp f.toAddMonoidHom) (by simp [h4]) i hi
  exact h2 (by simpa using h5)

/-- **Real dissections.** A dissection of a `W × H` rectangle into at least two squares with
different real sides is, up to scaling, a dissection in the integer model. -/
theorem exists_rect {S : Finset ℝ} {x y : ℝ → ℝ} (hW : 0 < W) (hH : 0 < H) (h2 : 2 ≤ S.card)
    (fits : ∀ i ∈ S, 0 < i ∧ (0 ≤ x i ∧ x i + i ≤ W) ∧ (0 ≤ y i ∧ y i + i ≤ H))
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i)
    (area : ∑ i ∈ S, i ^ 2 = W * H) :
    ∃ (c : ℝ) (W' H' : ℕ) (S' : Finset ℕ) (x' y' : ℕ → ℕ), 0 < c ∧ W = c * W' ∧ H = c * H' ∧
      S = S'.image (fun n : ℕ => c * n) ∧ Rect W' H' S' x' y' := by
  classical
  have packed : Packed S id x y W H := ⟨fun i hi => (fits i hi).2, apart⟩
  have hr := packed.rational (fun i hi => (fits i hi).1) hW hH area
  choose! r hr using hr
  -- the height is a rational multiple of the width as well
  let R : ℚ := ∑ i ∈ S, r i ^ 2
  have hR : H = R * W := by
    have h3 : W * H = W * (R * W) := by
      rw [← area, sum_congr rfl fun i hi => show i ^ 2 = (r i * W) ^ 2 by rw [← hr i hi, id]]
      simp only [R, mul_pow, ← sum_mul]
      push_cast
      ring
    exact mul_left_cancel₀ hW.ne' h3
  -- a common denominator
  let D : ℕ := R.den * ∏ i ∈ S, (r i).den
  have hD : 0 < D := Nat.mul_pos R.den_pos (prod_pos fun i _ => (r i).den_pos)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have clear {q : ℚ} (hq : 0 ≤ q) (hd : q.den ∣ D) : ∃ n : ℕ, (n : ℝ) = q * D := by
    obtain ⟨k, hk⟩ := hd
    refine ⟨q.num.toNat * k, ?_⟩
    have h3 : ((q.num.toNat : ℤ) : ℚ) = q.num := by rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
    have h4 : ((q.num.toNat * k : ℕ) : ℚ) = q * D := by
      rw [hk]
      push_cast at h3 ⊢
      rw [h3, ← mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast h4
  let c : ℝ := W / D
  have hc : 0 < c := div_pos hW hD'
  have scale {a : ℝ} {q : ℚ} {n : ℕ} (ha : a = q * W) (hn : (n : ℝ) = q * D) : a = c * n := by
    rw [ha, hn]
    simp only [c]
    field_simp
  have hpos {q : ℚ} {a : ℝ} (ha : 0 < a) (e : a = q * W) : 0 ≤ q := by
    rw [e] at ha
    exact_mod_cast (pos_of_mul_pos_left ha hW.le).le
  obtain ⟨H', hH'⟩ := clear (hpos hH hR) (Dvd.intro _ rfl)
  have hside : ∀ i ∈ S, ∃ n : ℕ, i = c * n := fun i hi => by
    obtain ⟨n, hn⟩ := clear (hpos (fits i hi).1 (hr i hi))
      ((dvd_prod_of_mem (fun i => (r i).den) hi).trans (Dvd.intro_left _ rfl))
    exact ⟨n, scale (hr i hi) hn⟩
  choose! g hg using hside
  have hWD : W = c * D := by simp only [c]; field_simp
  have hHc : H = c * H' := scale hR hH'
  have hS : S = (S.image g).image (fun n : ℕ => c * n) := by
    rw [image_image]
    ext a
    rw [mem_image]
    constructor
    · exact fun ha => ⟨a, ha, (hg a ha).symm⟩
    · rintro ⟨i, hi, rfl⟩
      rw [Function.comp, ← hg i hi]
      exact hi
  have hinj : Set.InjOn g S := fun i hi j hj h => by rw [hg i hi, hg j hj, h]
  -- integer lengths survive rounding down
  have floor {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (h : a + c * n ≤ b) :
      ⌊a / c⌋₊ + n ≤ ⌊b / c⌋₊ := by
    rw [← Nat.floor_add_natCast (div_nonneg ha hc.le)]
    refine Nat.floor_le_floor ?_
    rw [le_div_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne', mul_comm (n : ℝ)]
    exact h
  have whole (n : ℕ) : ⌊c * n / c⌋₊ = n := by
    rw [mul_div_cancel_left₀ _ hc.ne', Nat.floor_natCast]
  have mem {n : ℕ} (hn : n ∈ S.image g) : c * n ∈ S ∧ g (c * n) = n := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    rw [← hg i hi]
    exact ⟨hi, rfl⟩
  have natpos {n : ℕ} (h : 0 < c * n) : 0 < n := by
    exact_mod_cast pos_of_mul_pos_right h hc.le
  refine ⟨c, D, H', S.image g, fun n => ⌊x (c * n) / c⌋₊, fun n => ⌊y (c * n) / c⌋₊, hc, hWD, hHc,
    hS, hD, natpos (hHc ▸ hH), by rwa [card_image_of_injOn hinj], fun n hn => ?_,
    fun n hn m hm hne => ?_, ?_⟩
  · obtain ⟨h3, ⟨h4, h5⟩, h6, h7⟩ := fits _ (mem hn).1
    refine ⟨natpos h3, ?_, ?_⟩
    · have := floor h4 h5
      rwa [hWD, whole] at this
    · have := floor h6 h7
      rwa [hHc, whole] at this
  · obtain ⟨-, ⟨h4, -⟩, h6, -⟩ := fits _ (mem hn).1
    obtain ⟨-, ⟨h4', -⟩, h6', -⟩ := fits _ (mem hm).1
    have hne' : c * (n : ℝ) ≠ c * m := fun h =>
      hne (by exact_mod_cast mul_left_cancel₀ hc.ne' h)
    rcases apart _ (mem hn).1 _ (mem hm).1 hne' with h | h | h | h
    · exact Or.inl (floor h4 h)
    · exact Or.inr (Or.inl (floor h4' h))
    · exact Or.inr (Or.inr (Or.inl (floor h6 h)))
    · exact Or.inr (Or.inr (Or.inr (floor h6' h)))
  · have h3 : c ^ 2 * ((∑ n ∈ S.image g, n ^ 2 : ℕ) : ℝ) = c ^ 2 * ((D * H' : ℕ) : ℝ) := by
      push_cast
      rw [sum_image hinj, mul_sum, sum_congr rfl fun i hi =>
        show c ^ 2 * (g i : ℝ) ^ 2 = i ^ 2 by rw [← mul_pow, ← hg i hi], area, hHc, hWD]
      ring
    exact_mod_cast mul_left_cancel₀ (pow_ne_zero 2 hc.ne') h3

end TileGcd
