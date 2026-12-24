module

public import Repeats.Dense
public import Repeats.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weight of a triangle in a ring

Fix a point `c` and the ring of the points at a distance between `2 h` and `4 h` from it. The
distance, cut off at `2 h` and `4 h`, changes on a triangle by at most twice its weight: the
smaller of its side and `h`, or zero if the cut-off distance is constant on the triangle. The
square of the weight is at most the number of grid points of the triangle within `5 h` of `c`, and
all triangles together have at most `961 h ^ 2` such grid points.
-/

@[expose] public section

namespace Repeats

/-- The size of `z - c`, cut off below at `2 h` and above at `4 h`. -/
noncomputable def cut (c : ℝ × ℝ) (h : ℕ) (z : ℝ × ℝ) : ℝ :=
  max (2 * h) (min (4 * h) (size (z - c)))

theorem le_cut (c : ℝ × ℝ) (h : ℕ) (z : ℝ × ℝ) : (2 * h : ℝ) ≤ cut c h z := le_max_left _ _

theorem cut_le (c : ℝ × ℝ) (h : ℕ) (z : ℝ × ℝ) : cut c h z ≤ 4 * h :=
  max_le (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]) (min_le_left _ _)

theorem cut_eq_of_le {c : ℝ × ℝ} {h : ℕ} {z : ℝ × ℝ} (hz : size (z - c) ≤ 2 * h) :
    cut c h z = 2 * h :=
  max_eq_left ((min_le_right _ _).trans hz)

theorem cut_eq_of_ge {c : ℝ × ℝ} {h : ℕ} {z : ℝ × ℝ} (hz : 4 * h ≤ size (z - c)) :
    cut c h z = 4 * h := by
  rw [cut, min_eq_left hz]
  exact max_eq_right (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])

theorem lt_of_cut_lt {c : ℝ × ℝ} {h : ℕ} {p q : ℝ × ℝ} (lt : cut c h p < cut c h q) :
    size (p - c) < 4 * h ∧ 2 * h < size (q - c) := by
  constructor
  · by_contra hn
    rw [cut_eq_of_ge (not_lt.1 hn)] at lt
    exact absurd (cut_le c h q) (not_le.2 lt)
  · by_contra hn
    rw [cut_eq_of_le (not_lt.1 hn)] at lt
    exact absurd (le_cut c h p) (not_le.2 lt)

theorem cut_sub_le (c : ℝ × ℝ) (h : ℕ) (p q : ℝ × ℝ) : cut c h p - cut c h q ≤ size (p - q) := by
  have h₁ : size (p - c) ≤ size (q - c) + size (p - q) := by
    have := size_add_le (q - c) (p - q)
    rwa [sub_add_sub_cancel'] at this
  have h₀ := size_nonneg (p - q)
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  simp only [cut, max_def, min_def]
  split_ifs <;> linarith

namespace Tiling
variable {ι : Type*} (T : Tiling ι)

/-- The cut-off distance from `c` is not constant on the triangle `i`. -/
def Active (c : ℝ × ℝ) (h : ℕ) (i : ι) : Prop :=
  ∃ p q, T.Mem i p ∧ T.Mem i q ∧ cut c h p < cut c h q

open Classical in
/-- The weight of a triangle in the ring from `2 h` to `4 h` around `c`. -/
noncomputable def wt (c : ℝ × ℝ) (h : ℕ) (i : ι) : ℕ :=
  if T.Active c h i then min (T.side i) h else 0

open Classical in
/-- The number of grid points of a triangle within `5 h` of `c`. -/
noncomputable def nearPts (c : ℝ × ℝ) (h : ℕ) (i : ι) : ℕ :=
  ((T.gridPts i).filter fun g => size (g - c) < 5 * h).card

variable {T} {c : ℝ × ℝ} {h : ℕ} {i : ι}

theorem wt_of_not_active (act : ¬T.Active c h i) : T.wt c h i = 0 := by
  unfold wt
  split_ifs
  rfl

theorem wt_of_active (act : T.Active c h i) : T.wt c h i = min (T.side i) h := by
  unfold wt
  split_ifs
  rfl

/-- The cut-off distance changes on a triangle by at most twice its weight. -/
theorem abs_cut_sub_le {p q : ℝ × ℝ} (hp : T.Mem i p) (hq : T.Mem i q) :
    |cut c h p - cut c h q| ≤ 2 * (T.wt c h i : ℝ) := by
  have key : ∀ p q, T.Mem i p → T.Mem i q → cut c h p < cut c h q →
      cut c h q - cut c h p ≤ 2 * (T.wt c h i : ℝ) := by
    intro p q hp hq lt
    have l₁ := (cut_sub_le c h q p).trans (size_sub_le_side hq hp)
    have l₂ := cut_le c h q
    have l₃ := le_cut c h p
    rw [wt_of_active ⟨p, q, hp, hq, lt⟩, Nat.cast_min]
    rcases le_total (T.side i : ℝ) h with a | a
    · rw [min_eq_left a]
      linarith [(Nat.cast_nonneg (T.side i) : (0 : ℝ) ≤ T.side i)]
    · rw [min_eq_right a]
      linarith
  rcases lt_trichotomy (cut c h p) (cut c h q) with lt | e | lt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 lt)]
    exact key p q hp hq lt
  · rw [e, sub_self, abs_zero]
    positivity
  · rw [abs_of_pos (sub_pos.2 lt)]
    exact key q p hq hp lt

/-- The square of the weight is at most the number of grid points near `c`. -/
theorem wt_sq_le (hh : 2 ≤ h) : T.wt c h i ^ 2 ≤ T.nearPts c h i := by
  classical
  by_cases act : T.Active c h i
  · rw [wt_of_active act]
    obtain ⟨p, q, hp, -, lt⟩ := act
    have hp4 := (lt_of_cut_lt lt).1
    obtain ⟨α, β, key⟩ := exists_gridPts_near hp (m := min (T.side i) h) (min_le_left _ _)
      (by omega)
    have le : ((min (T.side i) h : ℕ) : ℝ) ≤ h := by exact_mod_cast min_le_right _ _
    have maps : Set.MapsTo (fun q : ℕ × ℕ => gridPt (T.base i) (3 * α + q.1) (3 * β + q.2))
        (Finset.range (min (T.side i) h) ×ˢ Finset.range (min (T.side i) h) : Finset (ℕ × ℕ))
        ((T.gridPts i).filter fun g => size (g - c) < 5 * h : Finset (ℝ × ℝ)) := by
      intro q hq
      have hq' := Finset.mem_product.1 (Finset.mem_coe.1 hq)
      rw [Finset.mem_range, Finset.mem_range] at hq'
      obtain ⟨m₁, m₂⟩ := key q.1 q.2 hq'.1 hq'.2
      have add := size_add_le (gridPt (T.base i) (3 * α + q.1) (3 * β + q.2) - p) (p - c)
      rw [sub_add_sub_cancel] at add
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨m₁, by linarith⟩)
    have inj : Set.InjOn (fun q : ℕ × ℕ => gridPt (T.base i) (3 * α + q.1) (3 * β + q.2))
        (Finset.range (min (T.side i) h) ×ˢ Finset.range (min (T.side i) h) : Finset (ℕ × ℕ)) := by
      intro q _ q' _ e
      have e' := @gridPt_injective (T.base i) (3 * α + q.1, 3 * β + q.2)
        (3 * α + q'.1, 3 * β + q'.2) e
      rw [Prod.mk.injEq] at e'
      exact Prod.ext (by omega) (by omega)
    have card := Finset.card_le_card_of_injOn _ maps inj
    rwa [Finset.card_product, Finset.card_range, ← sq] at card
  · rw [wt_of_not_active act]
    exact Nat.zero_le _

/-- All triangles together have at most `961 h ^ 2` grid points near `c`. -/
theorem sum_nearPts_le (A : Finset ι) (p₀ : ℝ × ℝ) (hh : 1 ≤ h)
    (grid : ∀ i ∈ A, ∀ g ∈ T.gridPts i, (3 : ℝ) • (g - p₀) ∈ lattice) :
    ∑ i ∈ A, T.nearPts c h i ≤ 961 * h ^ 2 := by
  classical
  have disj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      Disjoint ((T.gridPts i).filter fun g => size (g - c) < 5 * h)
        ((T.gridPts j).filter fun g => size (g - c) < 5 * h) := fun i _ j _ hij =>
    Finset.disjoint_filter_filter (gridPts_disjoint hij)
  have card := card_le_of_near
    (A.biUnion fun i => (T.gridPts i).filter fun g => size (g - c) < 5 * h) p₀ c (5 * h)
    (fun g hg => by
      obtain ⟨i, hi, hg⟩ := Finset.mem_biUnion.1 hg
      exact grid i hi g (Finset.mem_filter.1 hg).1)
    fun g hg => by
      obtain ⟨i, hi, hg⟩ := Finset.mem_biUnion.1 hg
      have lt := (Finset.mem_filter.1 hg).2
      have l₁ : |g.1 - c.1| ≤ size (g - c) := le_max_left _ _
      have l₂ : |g.2 - c.2| ≤ size (g - c) := le_max_right _ _
      push_cast
      exact ⟨by linarith, by linarith⟩
  rw [Finset.card_biUnion disj] at card
  calc ∑ i ∈ A, T.nearPts c h i ≤ (6 * (5 * h) + 1) ^ 2 := card
    _ ≤ (31 * h) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 961 * h ^ 2 := by ring

end Tiling
end Repeats
