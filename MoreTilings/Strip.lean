module

public import MoreTilings.Region
import Mathlib.Tactic

/-!
# No half-strip can be an end of a tiled region

In a half-strip of width `w`, the squares that cover `w + 1` cells at mutual distance `w`
are different and have sides at most `w`.
-/

@[expose] public section

namespace MoreTilings
open Finset

/-- Squares with sides in `S`, at most one of each side, cover exactly the region `R`. -/
def Fills (R : ℤ → ℤ → Prop) (S : Set ℕ) (x y : ℕ → ℤ) : Prop :=
  ∀ u v, (R u v → ∃ n ∈ S, Contains (x n) (y n) n u v) ∧
    ∀ n ∈ S, Contains (x n) (y n) n u v → R u v

theorem no_strip {R : ℤ → ℤ → Prop} {S : Set ℕ} {x y : ℕ → ℤ} (hT : Fills R S x y)
    {a b h : ℤ} (hs : ∀ v ≥ h, IsRun (fun u => R u v) a b) : False := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ, b - a = w := Int.eq_ofNat_of_zero_le (by have := (hs h le_rfl).1; omega)
  have cover (i : ℕ) : ∃ n ∈ S, Contains (x n) (y n) n a (h + i * w) := by
    have h1 := hs (h + i * w) (by have : (0 : ℤ) ≤ i * w := by positivity
                                  omega)
    exact (hT _ _).1 (h1.2.2.2 a le_rfl h1.1)
  choose g hgS hg using cover
  have small (i : ℕ) : g i ∈ Icc 1 w := by
    have h1 := hs (h + i * w) (by have : (0 : ℤ) ≤ i * w := by positivity
                                  omega)
    have h2 := hg i
    have h3 (u : ℤ) (hu : x (g i) ≤ u ∧ u < x (g i) + g i) : R u (h + i * w) :=
      (hT _ _).2 _ (hgS i) ⟨hu, h2.2⟩
    have h4 : ¬ (x (g i) ≤ a - 1 ∧ a - 1 < x (g i) + g i) := fun hu => h1.2.1 (h3 _ hu)
    have h5 : ¬ (x (g i) ≤ b ∧ b < x (g i) + g i) := fun hu => h1.2.2.1 (h3 _ hu)
    have h6 := h2.1
    have := h1.1
    rw [mem_Icc]
    omega
  obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (w + 1)) (t := Icc 1 w) (f := g) (by simp) (fun i _ => small i)
  have key {i j : ℕ} (hlt : i < j) (he : g i = g j) : False := by
    have h1 := (hg i).2
    have h2 := (hg j).2
    have h3 := (mem_Icc.mp (small i)).2
    rw [← he] at h2
    have h4 : ((i : ℤ) + 1) * w ≤ j * w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by positivity)
    rw [add_mul] at h4
    omega
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact key h1 he
  · exact key h1 he.symm

theorem Fills.swap {R : ℤ → ℤ → Prop} {S : Set ℕ} {x y : ℕ → ℤ} (h : Fills R S x y) :
    Fills (fun u v => R v u) S y x := by
  intro u v
  simpa only [Contains, and_comm] using h v u

theorem Fills.flip {R : ℤ → ℤ → Prop} {S : Set ℕ} {x y : ℕ → ℤ} (h : Fills R S x y) :
    Fills (fun u v => R u (-1 - v)) S x (fun n => -y n - n) := by
  intro u v
  have e (n : ℕ) : Contains (x n) (-y n - n) n u v ↔ Contains (x n) (y n) n u (-1 - v) := by
    unfold Contains; omega
  simpa only [e] using h u (-1 - v)

/-- **Theorem D, obstruction.** If a region has a half-strip end, no scaled copy of it can be
tiled by squares of different sides. -/
theorem Fills.no_halfStrip {R : ℤ → ℤ → Prop} {S : Set ℕ} {x y : ℕ → ℤ} {c : ℕ} (hc : 1 ≤ c)
    (h : Fills (fun u v => R (u / c) (v / c)) S x y) : ¬ HasHalfStrip R := by
  have h0 : (0 : ℤ) < c := by exact_mod_cast hc
  have run {T : ℤ → Prop} {a b : ℤ} (hT : IsRun T a b) :
      IsRun (fun u => T (u / c)) (c * a) (c * b) := by
    refine ⟨mul_lt_mul_of_pos_left hT.1 h0, ?_, ?_, fun u h1 h2 => hT.2.2.2 _ ?_ ?_⟩
    · have : (c * a - 1) / (c : ℤ) = a - 1 := by
        rw [Int.ediv_eq_iff_of_pos h0]
        constructor <;> nlinarith
      beta_reduce
      rw [this]; exact hT.2.1
    · beta_reduce
      rw [Int.mul_ediv_cancel_left _ h0.ne']; exact hT.2.2.1
    · rw [Int.le_ediv_iff_mul_le h0, mul_comm]; exact h1
    · rw [Int.ediv_lt_iff_lt_mul h0, mul_comm]; exact h2
  have up {r z : ℤ} (hz : z ≥ c * r) : z / c ≥ r := by
    rw [ge_iff_le, Int.le_ediv_iff_mul_le h0, mul_comm]; exact hz
  have down {r z : ℤ} (hz : z ≥ -(c * r)) : (-1 - z) / c ≤ r := by
    rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul h0]
    nlinarith
  rintro ⟨a, b, r, hs | hs | hs | hs⟩
  · exact no_strip h (h := c * r) fun v hv => run (hs _ (up hv))
  · exact no_strip h.flip (h := -(c * r)) fun v hv => run (hs _ (down hv))
  · exact no_strip h.swap (h := c * r) fun v hv => run (hs _ (up hv))
  · exact no_strip h.swap.flip (h := -(c * r)) fun v hv => run (hs _ (down hv))

end MoreTilings
