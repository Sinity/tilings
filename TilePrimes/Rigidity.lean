module

public import TileGcd.Real
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Rigidity

Move the vertical and the horizontal lines of a dissection so that every tile stays a square.
Then the motion is a change of scale (`Packed.rigid`). Equal tiles are allowed, and all
coordinates are real.

If the width does not change, compare areas for the motion and its reverse, as in
`Packed.map_side`: no tile changes its size (`Packed.still`). Then walk through the tiles to
the edge of the board; a tile that ends at a given line exists by `Packed.exists_left`.
-/

namespace TileGcd
open Finset

variable {ι : Type*} {S : Finset ι} {s x y : ι → ℝ} {W H : ℝ}

/-- The positions of the lines on one axis: `0`, the far edge `W`, and both ends of every tile. -/
def lines (S : Finset ι) (s x : ι → ℝ) (W : ℝ) : Set ℝ :=
  {u | u = 0 ∨ u = W ∨ ∃ i ∈ S, u = x i ∨ u = x i + s i}

/-- Exchange the two axes. -/
theorem Packed.swap (h : Packed S s x y W H) : Packed S s y x H W :=
  ⟨fun i hi => (h.fits i hi).symm, fun i hi j hj ne => by
    rcases h.apart i hi j hj ne with h | h | h | h <;> simp [h]⟩

/-- A motion of the lines that keeps the width and keeps every tile a square changes no tile. -/
theorem Packed.still (h : Packed S s x y W H) (hs : ∀ i ∈ S, 0 < s i) (hW : 0 < W)
    (hH : 0 < H) (area : ∑ i ∈ S, s i ^ 2 = W * H) {f g : ℝ → ℝ} (f0 : f 0 = 0) (g0 : g 0 = 0)
    (fW : f W = 0) (sq : ∀ i ∈ S, f (x i + s i) - f (x i) = g (y i + s i) - g (y i)) :
    ∀ i ∈ S, f (x i + s i) = f (x i) := by
  let z (i : ι) : ℝ := f (x i + s i) - f (x i)
  -- for small `t` the moved lines keep their order
  have keep (φ : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
      ∀ᶠ t in nhds (0 : ℝ), a + t * φ a ≤ b + t * φ b := by
    rcases hab.eq_or_lt with rfl | hab
    · exact .of_forall fun t => le_rfl
    · have lim (a : ℝ) : Filter.Tendsto (fun t => a + t * φ a) (nhds 0) (nhds a) := by
        have : Continuous fun t : ℝ => a + t * φ a := by fun_prop
        simpa using this.tendsto 0
      exact ((lim a).eventually_lt (lim b) hab).mono fun t ht => ht.le
  have mx (t : ℝ) (i : ι) :
      x i + t * f (x i) + (s i + t * z i) = x i + s i + t * f (x i + s i) := by
    simp only [z]
    ring
  have my (t : ℝ) {i : ι} (hi : i ∈ S) :
      y i + t * g (y i) + (s i + t * z i) = y i + s i + t * g (y i + s i) := by
    simp only [z, sq i hi]
    ring
  have hfits : ∀ᶠ t in nhds (0 : ℝ), ∀ i ∈ S,
      ((0 ≤ x i + t * f (x i) ∧ x i + t * f (x i) + (s i + t * z i) ≤ W) ∧
        (0 ≤ y i + t * g (y i) ∧ y i + t * g (y i) + (s i + t * z i) ≤ H + t * g H)) ∧
      0 ≤ s i + t * z i := by
    refine (Filter.eventually_all_finset S).mpr fun i hi => ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.fits i hi
    filter_upwards [keep f h1, keep f h2, keep g h3, keep g h4,
      keep f (le_add_of_nonneg_right (hs i hi).le : x i ≤ x i + s i)] with t k1 k2 k3 k4 k5
    rw [mx, my t hi]
    simp only [f0, g0, fW, mul_zero, add_zero] at k1 k2 k3
    exact ⟨⟨⟨k1, k2⟩, k3, k4⟩, by linarith [mx t i]⟩
  have hapart : ∀ᶠ t in nhds (0 : ℝ), ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      x i + t * f (x i) + (s i + t * z i) ≤ x j + t * f (x j) ∨
      x j + t * f (x j) + (s j + t * z j) ≤ x i + t * f (x i) ∨
      y i + t * g (y i) + (s i + t * z i) ≤ y j + t * g (y j) ∨
      y j + t * g (y j) + (s j + t * z j) ≤ y i + t * g (y i) := by
    refine (Filter.eventually_all_finset S).mpr fun i hi =>
      (Filter.eventually_all_finset S).mpr fun j hj => ?_
    by_cases hij : i = j
    · exact .of_forall fun t h => absurd hij h
    simp only [mx, my _ hi, my _ hj]
    rcases h.apart i hi j hj hij with h | h | h | h
    · exact (keep f h).mono fun t ht _ => Or.inl ht
    · exact (keep f h).mono fun t ht _ => Or.inr (Or.inl ht)
    · exact (keep g h).mono fun t ht _ => Or.inr (Or.inr (Or.inl ht))
    · exact (keep g h).mono fun t ht _ => Or.inr (Or.inr (Or.inr ht))
  have harea : ∀ᶠ t in nhds (0 : ℝ),
      t * (2 * ∑ i ∈ S, s i * z i - W * g H) + t ^ 2 * ∑ i ∈ S, z i ^ 2 ≤ 0 := by
    filter_upwards [hfits, hapart, keep g hH.le] with t h1 h2 h3
    have h4 := Packed.area_le ⟨fun i hi => (h1 i hi).1, h2⟩ (fun i hi => (h1 i hi).2) hW.le
      (by simpa [g0] using h3)
    have h5 : ∑ i ∈ S, (s i + t * z i) ^ 2 =
        W * H + 2 * t * ∑ i ∈ S, s i * z i + t ^ 2 * ∑ i ∈ S, z i ^ 2 := by
      rw [← area, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h5] at h4
    linarith
  have hneg := (show Filter.Tendsto (fun t : ℝ => -t) (nhds 0) (nhds 0) by
    simpa using (continuous_neg (G := ℝ)).tendsto 0).eventually harea
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (harea.and hneg)
  obtain ⟨h1, h2⟩ := hball (show dist (ε / 2) 0 < ε by
    rw [Real.dist_0_eq_abs, abs_of_pos (by linarith)]
    linarith)
  have h3 : ∑ i ∈ S, z i ^ 2 ≤ 0 := by
    have h4 : 0 < (ε / 2) ^ 2 := by positivity
    by_contra! h5
    have := mul_pos h4 h5
    linarith
  intro i hi
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (z i)).mp
      (h3.antisymm (sum_nonneg fun i _ => sq_nonneg _)) i hi))

/-- Just left of every point of the board, on or above its height, there is a tile. -/
theorem Packed.exists_left (h : Packed S s x y W H) (hs : ∀ i ∈ S, 0 < s i)
    (area : ∑ i ∈ S, s i ^ 2 = W * H) {u v : ℝ} (hu : 0 < u) (huW : u ≤ W) (hv : 0 ≤ v)
    (hvH : v < H) : ∃ i ∈ S, (x i < u ∧ u ≤ x i + s i) ∧ (y i ≤ v ∧ v < y i + s i) := by
  classical
  by_contra! hno
  -- otherwise there is room for a small square
  have room {a b : ℝ} (hab : a < b) : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), a + e ≤ b := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [Iio_mem_nhds (sub_pos.mpr hab)] with e he
    rw [Set.mem_Iio] at he
    linarith
  have hsep : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i ∈ S,
      u - e + e ≤ x i ∨ x i + s i ≤ u - e ∨ v + e ≤ y i ∨ y i + s i ≤ v := by
    refine (Filter.eventually_all_finset S).mpr fun i hi => ?_
    rcases le_or_gt u (x i) with h1 | h1
    · exact .of_forall fun e => Or.inl (by linarith)
    rcases lt_or_ge (x i + s i) u with h2 | h2
    · exact (room h2).mono fun e he => Or.inr (Or.inl (by linarith))
    rcases lt_or_ge v (y i) with h3 | h3
    · exact (room h3).mono fun e he => Or.inr (Or.inr (Or.inl he))
    · exact .of_forall fun e => Or.inr (Or.inr (Or.inr (hno i hi ⟨h1, h2⟩ h3)))
  obtain ⟨e, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
    (((hsep.and (room hu)).and (room hvH)).and self_mem_nhdsWithin).exists
  have hle := Packed.area_le (S := insertNone S) (s := fun o => o.elim e s)
    (x := fun o => o.elim (u - e) x) (y := fun o => o.elim v y) (W := W) (H := H)
    ⟨by
      rw [forall_mem_insertNone]
      exact ⟨⟨⟨by simp only [Option.elim]; linarith, by simp only [Option.elim]; linarith⟩, hv, h3⟩,
        h.fits⟩, by
      simp only [forall_mem_insertNone, Option.elim]
      refine ⟨⟨fun h => absurd rfl h, fun i hi _ => h1 i hi⟩, fun i hi => ⟨fun _ => ?_,
        fun j hj ne => h.apart i hi j hj (by simpa using ne)⟩⟩
      rcases h1 i hi with h | h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]⟩
    (by
      rw [forall_mem_insertNone]
      exact ⟨h4.le, fun i hi => (hs i hi).le⟩) (hu.le.trans huW) (hv.trans hvH.le)
  rw [sum_insertNone] at hle
  simp only [Option.elim, area] at hle
  have := pow_pos h4 2
  linarith

/-- If `f` agrees at the two ends of every tile and is zero at `0`, it is zero on all lines. -/
theorem Packed.walk (h : Packed S s x y W H) (hs : ∀ i ∈ S, 0 < s i) (hW : 0 < W) (hH : 0 < H)
    (area : ∑ i ∈ S, s i ^ 2 = W * H) {f : ℝ → ℝ} (f0 : f 0 = 0)
    (hf : ∀ i ∈ S, f (x i + s i) = f (x i)) : ∀ u ∈ lines S s x W, f u = 0 := by
  have left : ∀ i ∈ S, f (x i) = 0 := by
    by_contra! hne
    obtain ⟨k, hk, hk0⟩ := hne
    obtain ⟨i, hi, hmin⟩ := (S.filter fun i => f (x i) ≠ 0).exists_min_image x
      ⟨k, mem_filter.mpr ⟨hk, hk0⟩⟩
    obtain ⟨hi, hi0⟩ := mem_filter.mp hi
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h.fits i hi
    have si := hs i hi
    have xpos : 0 < x i := a1.lt_of_ne fun e => hi0 (by rw [← e, f0])
    obtain ⟨j, hj, ⟨b1, b2⟩, b3, b4⟩ :=
      h.exists_left hs area xpos (by linarith) a3 (by linarith : y i < H)
    have e : x j + s j = x i := by
      rcases h.apart i hi j hj (by rintro rfl; exact b1.false) with h | h | h | h <;> linarith
    have : f (x j) ≠ 0 := by rwa [← hf j hj, e]
    exact absurd (hmin j (mem_filter.mpr ⟨hj, this⟩)) (not_le.mpr b1)
  rintro u (rfl | rfl | ⟨i, hi, rfl | rfl⟩)
  · exact f0
  · obtain ⟨j, hj, ⟨-, b⟩, -⟩ := h.exists_left hs area hW le_rfl le_rfl hH
    rw [((h.fits j hj).1.2.antisymm b).symm, hf j hj, left j hj]
  · exact left i hi
  · rw [hf i hi, left i hi]

/-- **Rigidity.** Squares, some of them possibly equal, tile a `W × H` rectangle. Let `f` and `g`
be functions on the vertical and on the horizontal lines that are zero at `0` and have the same
increment along the two sides of every tile. Then both are multiplication by the same number. -/
theorem Packed.rigid (h : Packed S s x y W H) (hs : ∀ i ∈ S, 0 < s i) (hW : 0 < W)
    (hH : 0 < H) (area : ∑ i ∈ S, s i ^ 2 = W * H) {f g : ℝ → ℝ} (f0 : f 0 = 0) (g0 : g 0 = 0)
    (sq : ∀ i ∈ S, f (x i + s i) - f (x i) = g (y i + s i) - g (y i)) :
    ∃ c : ℝ, (∀ u ∈ lines S s x W, f u = c * u) ∧ ∀ v ∈ lines S s y H, g v = c * v := by
  let c := f W / W
  let f' (u : ℝ) := f u - c * u
  let g' (v : ℝ) := g v - c * v
  have f0' : f' 0 = 0 := by simp [f', f0]
  have g0' : g' 0 = 0 := by simp [g', g0]
  have sq' : ∀ i ∈ S, f' (x i + s i) - f' (x i) = g' (y i + s i) - g' (y i) := fun i hi => by
    simp only [f', g']
    linear_combination sq i hi
  have hf := h.still hs hW hH area f0' g0' (by simp only [f', c]; field_simp; ring) sq'
  have hg : ∀ i ∈ S, g' (y i + s i) = g' (y i) := fun i hi => by
    rw [← sub_eq_zero, ← sq' i hi, hf i hi, sub_self]
  exact ⟨c, fun u hu => sub_eq_zero.mp (h.walk hs hW hH area f0' hf u hu),
    fun v hv => sub_eq_zero.mp (h.swap.walk hs hH hW (by rw [area, mul_comm]) g0' hg v hv)⟩

end TileGcd
