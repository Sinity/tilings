module

public import Repeats.Cut
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chains of triangles that cross a ring

A chain is a sequence of `L + 1` triangles in which each one touches the next one. Take chains with
different triangles whose grid points lie in one lattice. If all of them go from the distance `2 h₀`
from a point to the distance `2 · 4 ^ J h₀`, then their number `b` satisfies
`J (b - 961) ^ 2 ≤ 961 b (L + 1)` (`card_chains_le`): few chains cross a wide ring. This is the
method of extremal length, with areas counted by grid points. So among many pairs of chains that
start near the point there is a pair that stays near it (`exists_pair`).
-/

@[expose] public section

namespace Repeats
namespace Tiling
variable {ι : Type*} {T : Tiling ι}

theorem abs_sub_le_sum_Icc {g : ℝ × ℝ → ℝ} {ω : ι → ℝ}
    (hω : ∀ i p q, T.Mem i p → T.Mem i q → |g p - g q| ≤ ω i) {tile : ℕ → ι} {L : ℕ}
    (touch : ∀ k < L, ∃ z, T.Mem (tile k) z ∧ T.Mem (tile (k + 1)) z) {k₁ : ℕ} {z₁ : ℝ × ℝ}
    (m₁ : T.Mem (tile k₁) z₁) : ∀ d, k₁ + d ≤ L → ∀ z₂, T.Mem (tile (k₁ + d)) z₂ →
      |g z₁ - g z₂| ≤ ∑ k ∈ Finset.Icc k₁ (k₁ + d), ω (tile k) := by
  intro d
  induction d with
  | zero =>
    intro _ z₂ m₂
    rw [add_zero, Finset.Icc_self, Finset.sum_singleton]
    exact hω _ _ _ m₁ m₂
  | succ d ih =>
    intro hd z₂ m₂
    obtain ⟨z, hz, hz'⟩ := touch (k₁ + d) (by omega)
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
    exact (abs_sub_le _ (g z) _).trans (add_le_add (ih (by omega) z hz) (hω _ _ _ hz' m₂))

/-- **Along a chain** a function changes by at most the sum of its changes on the triangles. -/
theorem abs_sub_le_sum {g : ℝ × ℝ → ℝ} {ω : ι → ℝ}
    (hω : ∀ i p q, T.Mem i p → T.Mem i q → |g p - g q| ≤ ω i) (hω₀ : ∀ i, 0 ≤ ω i) {tile : ℕ → ι}
    {L : ℕ} (touch : ∀ k < L, ∃ z, T.Mem (tile k) z ∧ T.Mem (tile (k + 1)) z) {k₁ k₂ : ℕ}
    (h₁ : k₁ ≤ L) (h₂ : k₂ ≤ L) {z₁ z₂ : ℝ × ℝ} (m₁ : T.Mem (tile k₁) z₁)
    (m₂ : T.Mem (tile k₂) z₂) : |g z₁ - g z₂| ≤ ∑ k ∈ Finset.range (L + 1), ω (tile k) := by
  have sub : ∀ a d, a + d ≤ L → ∑ k ∈ Finset.Icc a (a + d), ω (tile k) ≤
      ∑ k ∈ Finset.range (L + 1), ω (tile k) := fun a d h =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.2 (by
      have := (Finset.mem_Icc.1 hk).2
      omega)) fun _ _ _ => hω₀ _
  rcases le_total k₁ k₂ with le | le
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    exact (abs_sub_le_sum_Icc hω touch m₁ d h₂ z₂ m₂).trans (sub k₁ d h₂)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [abs_sub_comm]
    exact (abs_sub_le_sum_Icc hω touch m₂ d h₁ z₁ m₁).trans (sub k₂ d h₁)

/-- **One ring.** If `b` chains go from the distance `2 h` to the distance `4 h`, then at least
`(b - 961) ^ 2 / 961` of their triangles have a side less than `h` and meet the ring. -/
theorem sq_card_sub_le {σ : Type*} (B : Finset σ) (tile : σ → ℕ → ι) (c p₀ : ℝ × ℝ) {h L : ℕ}
    (hh : 2 ≤ h)
    (inj : ∀ s ∈ B, ∀ s' ∈ B, ∀ k k', k ≤ L → k' ≤ L → tile s k = tile s' k' → s = s' ∧ k = k')
    (touch : ∀ s ∈ B, ∀ k < L, ∃ z, T.Mem (tile s k) z ∧ T.Mem (tile s (k + 1)) z)
    (grid : ∀ s ∈ B, ∀ k ≤ L, ∀ g ∈ T.gridPts (tile s k), (3 : ℝ) • (g - p₀) ∈ lattice)
    (near : ∀ s ∈ B, ∃ k ≤ L, ∃ z, T.Mem (tile s k) z ∧ size (z - c) ≤ 2 * h)
    (far : ∀ s ∈ B, ∃ k ≤ L, ∃ z, T.Mem (tile s k) z ∧ 4 * h ≤ size (z - c)) :
    ∃ S : Finset ι, (∀ i ∈ S, (∃ s ∈ B, ∃ k ≤ L, tile s k = i) ∧ T.Active c h i ∧ T.side i < h) ∧
      (B.card - 961) ^ 2 ≤ 961 * S.card := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = (B ×ˢ Finset.range (L + 1)).image fun q : σ × ℕ => tile q.1 q.2 :=
    ⟨_, rfl⟩
  refine ⟨A.filter fun i => T.Active c h i ∧ T.side i < h, fun i hi => ?_, ?_⟩
  · obtain ⟨hi, act⟩ := Finset.mem_filter.1 hi
    rw [hA] at hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_product, Finset.mem_range] at hq
    exact ⟨⟨q.1, hq.1, q.2, by omega, rfl⟩, act⟩
  have injA : Set.InjOn (fun q : σ × ℕ => tile q.1 q.2)
      (B ×ˢ Finset.range (L + 1) : Finset (σ × ℕ)) := by
    intro q hq q' hq' e
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hq hq'
    obtain ⟨e₁, e₂⟩ := inj q.1 hq.1 q'.1 hq'.1 q.2 q'.2 (by omega) (by omega) e
    exact Prod.ext e₁ e₂
  have gridA : ∀ i ∈ A, ∀ g ∈ T.gridPts i, (3 : ℝ) • (g - p₀) ∈ lattice := by
    intro i hi
    rw [hA] at hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_product, Finset.mem_range] at hq
    exact grid q.1 hq.1 q.2 (by omega)
  -- every chain crosses the ring
  have chain : ∀ s ∈ B, h ≤ ∑ k ∈ Finset.range (L + 1), T.wt c h (tile s k) := by
    intro s hs
    obtain ⟨k₁, hk₁, z₁, m₁, n₁⟩ := near s hs
    obtain ⟨k₂, hk₂, z₂, m₂, f₂⟩ := far s hs
    have path := abs_sub_le_sum (g := cut c h) (ω := fun i => 2 * (T.wt c h i : ℝ))
      (fun i p q hp hq => abs_cut_sub_le hp hq) (fun i => by positivity) (touch s hs) hk₂ hk₁ m₂ m₁
    rw [cut_eq_of_le n₁, cut_eq_of_ge f₂, show (4 * h : ℝ) - 2 * h = 2 * h by ring,
      abs_of_nonneg (by positivity), ← Finset.mul_sum] at path
    have le : (h : ℝ) ≤ ∑ k ∈ Finset.range (L + 1), (T.wt c h (tile s k) : ℝ) := by linarith
    exact_mod_cast le
  have total : B.card * h ≤ ∑ i ∈ A, T.wt c h i := by
    rw [hA, Finset.sum_image injA, Finset.sum_product]
    calc B.card * h = ∑ _s ∈ B, h := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ B, ∑ k ∈ Finset.range (L + 1), T.wt c h (tile s k) := Finset.sum_le_sum chain
  have pts := sum_nearPts_le (c := c) A p₀ (by omega : 1 ≤ h) gridA
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => T.Active c h i ∧ T.side i < h)] at total
  -- the triangles with a side of at least `h`
  have large : (∑ i ∈ A.filter (fun i => ¬(T.Active c h i ∧ T.side i < h)), T.wt c h i) * h ≤
      961 * h * h := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ A)).trans (pts.trans (by
        rw [mul_assoc, sq])))
    have hi' := (Finset.mem_filter.1 hi).2
    by_cases act : T.Active c h i
    · have le : h ≤ T.side i := by
        by_contra hn
        exact hi' ⟨act, by omega⟩
      have sq := wt_sq_le (T := T) (c := c) (i := i) hh
      rw [wt_of_active act, min_eq_right le] at sq ⊢
      rwa [pow_two] at sq
    · rw [wt_of_not_active act, zero_mul]
      exact Nat.zero_le _
  have large' := Nat.le_of_mul_le_mul_right large (by omega)
  -- the other ones
  have small : (∑ i ∈ A.filter (fun i => T.Active c h i ∧ T.side i < h), T.wt c h i) ^ 2 ≤
      (A.filter fun i => T.Active c h i ∧ T.side i < h).card * (961 * h ^ 2) :=
    sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _
      ((Finset.sum_le_sum fun i _ => wt_sq_le hh).trans
        ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ A)).trans pts)))
  have key : (B.card - 961) * h ≤
      ∑ i ∈ A.filter (fun i => T.Active c h i ∧ T.side i < h), T.wt c h i := by
    rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
    omega
  refine Nat.le_of_mul_le_mul_right (c := h ^ 2) ?_ (by positivity)
  calc (B.card - 961) ^ 2 * h ^ 2 = ((B.card - 961) * h) ^ 2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left key 2
    _ ≤ _ := small
    _ = _ := by ring

/-- **Few chains cross a wide ring.** -/
theorem card_chains_le {σ : Type*} (B : Finset σ) (tile : σ → ℕ → ι) (c p₀ : ℝ × ℝ) {h₀ J L : ℕ}
    (hh : 2 ≤ h₀)
    (inj : ∀ s ∈ B, ∀ s' ∈ B, ∀ k k', k ≤ L → k' ≤ L → tile s k = tile s' k' → s = s' ∧ k = k')
    (touch : ∀ s ∈ B, ∀ k < L, ∃ z, T.Mem (tile s k) z ∧ T.Mem (tile s (k + 1)) z)
    (grid : ∀ s ∈ B, ∀ k ≤ L, ∀ g ∈ T.gridPts (tile s k), (3 : ℝ) • (g - p₀) ∈ lattice)
    (near : ∀ s ∈ B, ∃ k ≤ L, ∃ z, T.Mem (tile s k) z ∧ size (z - c) ≤ 2 * h₀)
    (far : ∀ s ∈ B, ∃ k ≤ L, ∃ z, T.Mem (tile s k) z ∧ 2 * (4 ^ J * h₀ : ℕ) ≤ size (z - c)) :
    J * (B.card - 961) ^ 2 ≤ 961 * (B.card * (L + 1)) := by
  classical
  have shell : ∀ t, ∃ S : Finset ι, t < J →
      (∀ i ∈ S, (∃ s ∈ B, ∃ k ≤ L, tile s k = i) ∧ T.Active c (h₀ * 4 ^ t) i ∧
        T.side i < h₀ * 4 ^ t) ∧ (B.card - 961) ^ 2 ≤ 961 * S.card := by
    intro t
    by_cases ht : t < J
    · have one : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
      have le : 4 * (h₀ * 4 ^ t) ≤ 2 * (4 ^ J * h₀) := by
        calc 4 * (h₀ * 4 ^ t) = 4 ^ (t + 1) * h₀ := by ring
          _ ≤ 4 ^ J * h₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) ht)
          _ ≤ 2 * (4 ^ J * h₀) := Nat.le_mul_of_pos_left _ (by norm_num)
      have le' : (4 : ℝ) * (h₀ * 4 ^ t : ℕ) ≤ 2 * (4 ^ J * h₀ : ℕ) := by exact_mod_cast le
      have ge : (2 : ℝ) * h₀ ≤ 2 * (h₀ * 4 ^ t : ℕ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right h₀ one)
      obtain ⟨S, hS⟩ := sq_card_sub_le B tile c p₀ (hh.trans (Nat.le_mul_of_pos_right _ one)) inj
        touch grid (fun s hs => by
          obtain ⟨k, hk, z, hz, n⟩ := near s hs
          exact ⟨k, hk, z, hz, n.trans ge⟩)
        fun s hs => by
          obtain ⟨k, hk, z, hz, f⟩ := far s hs
          exact ⟨k, hk, z, hz, le'.trans f⟩
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => absurd h ht⟩
  choose S hS using shell
  -- a triangle with a small side meets only one ring
  have lt : ∀ t t', t < t' → t' < J → Disjoint (S t) (S t') := by
    intro t t' htt ht'
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    obtain ⟨-, ⟨p, q, hp, -, lt⟩, small⟩ := (hS t (by omega)).1 i hi
    obtain ⟨-, ⟨p', q', -, hq', lt'⟩, -⟩ := (hS t' ht').1 i hi'
    have a := (lt_of_cut_lt lt).1
    have b := (lt_of_cut_lt lt').2
    have d := size_sub_le_add hp hq' c
    have grow : 4 * (h₀ * 4 ^ t) ≤ h₀ * 4 ^ t' := by
      calc 4 * (h₀ * 4 ^ t) = h₀ * 4 ^ (t + 1) := by ring
        _ ≤ h₀ * 4 ^ t' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) htt)
    have grow' : (4 : ℝ) * (h₀ * 4 ^ t : ℕ) ≤ (h₀ * 4 ^ t' : ℕ) := by exact_mod_cast grow
    have small' : (T.side i : ℝ) < (h₀ * 4 ^ t : ℕ) := by exact_mod_cast small
    have pos : (0 : ℝ) ≤ (h₀ * 4 ^ t : ℕ) := Nat.cast_nonneg _
    linarith
  have disj : ∀ t ∈ Finset.range J, ∀ t' ∈ Finset.range J, t ≠ t' → Disjoint (S t) (S t') :=
    fun t ht t' ht' ne => (lt_or_gt_of_ne ne).elim (fun h => lt t t' h (Finset.mem_range.1 ht'))
      fun h => (lt t' t h (Finset.mem_range.1 ht)).symm
  have sub : (Finset.range J).biUnion S ⊆
      (B ×ˢ Finset.range (L + 1)).image fun q : σ × ℕ => tile q.1 q.2 := by
    intro i hi
    obtain ⟨t, ht, hi⟩ := Finset.mem_biUnion.1 hi
    obtain ⟨⟨s, hs, k, hk, rfl⟩, -⟩ := (hS t (Finset.mem_range.1 ht)).1 i hi
    exact Finset.mem_image.2 ⟨(s, k), Finset.mk_mem_product hs (Finset.mem_range.2 (by omega)), rfl⟩
  calc J * (B.card - 961) ^ 2 = ∑ _t ∈ Finset.range J, (B.card - 961) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ t ∈ Finset.range J, 961 * (S t).card :=
        Finset.sum_le_sum fun t ht => (hS t (Finset.mem_range.1 ht)).2
    _ = 961 * ((Finset.range J).biUnion S).card := by rw [Finset.card_biUnion disj, Finset.mul_sum]
    _ ≤ 961 * (B.card * (L + 1)) := Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range])))

/-- **A pair of chains that stays near.** Among `n` pairs of chains that start within `2 h₀` of a
point, one pair stays within `2 · 4 ^ J h₀` of it, if `J n > 3844 (L + 1)`. -/
theorem exists_pair (tile : ℤ → ℕ → ι) (c p₀ : ℝ × ℝ) {h₀ J L n : ℕ} {s₁ : ℤ} (hh : 2 ≤ h₀)
    (inj : ∀ s s' k k', s₁ ≤ s → s < s₁ + 2 * n → s₁ ≤ s' → s' < s₁ + 2 * n → k ≤ L → k' ≤ L →
      tile s k = tile s' k' → s = s' ∧ k = k')
    (touch : ∀ s, s₁ ≤ s → s < s₁ + 2 * n → ∀ k < L,
      ∃ z, T.Mem (tile s k) z ∧ T.Mem (tile s (k + 1)) z)
    (grid : ∀ s, s₁ ≤ s → s < s₁ + 2 * n → ∀ k ≤ L, ∀ g ∈ T.gridPts (tile s k),
      (3 : ℝ) • (g - p₀) ∈ lattice)
    (near : ∀ s, s₁ ≤ s → s < s₁ + 2 * n → ∃ k ≤ L, ∃ z, T.Mem (tile s k) z ∧ size (z - c) ≤ 2 * h₀)
    (hn : 1922 ≤ n) (hJ : 3844 * (L + 1) < J * n) :
    ∃ s, s₁ ≤ s ∧ s + 1 < s₁ + 2 * n ∧ ∀ k ≤ L, ∀ z,
      T.Mem (tile s k) z ∨ T.Mem (tile (s + 1) k) z → size (z - c) < 2 * (4 ^ J * h₀ : ℕ) := by
  by_contra hc
  have bad : ∀ j : ℕ, ∃ s : ℤ, j < n → (s = s₁ + 2 * j ∨ s = s₁ + 2 * j + 1) ∧
      ∃ k ≤ L, ∃ z, T.Mem (tile s k) z ∧ 2 * (4 ^ J * h₀ : ℕ) ≤ size (z - c) := by
    intro j
    by_cases hj : j < n
    · obtain ⟨k, hk, z, hz, far⟩ : ∃ k ≤ L, ∃ z,
          (T.Mem (tile (s₁ + 2 * j) k) z ∨ T.Mem (tile (s₁ + 2 * j + 1) k) z) ∧
            2 * (4 ^ J * h₀ : ℕ) ≤ size (z - c) := by
        by_contra hn'
        refine hc ⟨s₁ + 2 * j, by omega, by omega, fun k hk z hz => ?_⟩
        by_contra hlt
        exact hn' ⟨k, hk, z, hz, not_lt.1 hlt⟩
      rcases hz with hz | hz
      · exact ⟨s₁ + 2 * j, fun _ => ⟨Or.inl rfl, k, hk, z, hz, far⟩⟩
      · exact ⟨s₁ + 2 * j + 1, fun _ => ⟨Or.inr rfl, k, hk, z, hz, far⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose β hβ using bad
  have mem : ∀ j ∈ Finset.range n, s₁ ≤ β j ∧ β j < s₁ + 2 * n := fun j hj => by
    have := (hβ j (Finset.mem_range.1 hj)).1
    rw [Finset.mem_range] at hj
    omega
  have key := card_chains_le (Finset.range n) (fun j => tile (β j)) c p₀ hh
    (fun j hj j' hj' k k' hk hk' e => by
      obtain ⟨e₁, e₂⟩ := inj _ _ k k' (mem j hj).1 (mem j hj).2 (mem j' hj').1 (mem j' hj').2 hk
        hk' e
      have h₁ := (hβ j (Finset.mem_range.1 hj)).1
      have h₂ := (hβ j' (Finset.mem_range.1 hj')).1
      exact ⟨by omega, e₂⟩)
    (fun j hj => touch _ (mem j hj).1 (mem j hj).2) (fun j hj => grid _ (mem j hj).1 (mem j hj).2)
    (fun j hj => near _ (mem j hj).1 (mem j hj).2) fun j hj => (hβ j (Finset.mem_range.1 hj)).2
  rw [Finset.card_range] at key
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 961 := ⟨n - 961, by omega⟩
  rw [Nat.add_sub_cancel] at key
  have four : (m + 961) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
  have le : J * (m + 961) * (m + 961) ≤ 3844 * (L + 1) * (m + 961) := by
    calc J * (m + 961) * (m + 961) = J * (m + 961) ^ 2 := by ring
      _ ≤ J * (4 * m ^ 2) := Nat.mul_le_mul_left _ four
      _ = 4 * (J * m ^ 2) := by ring
      _ ≤ 4 * (961 * ((m + 961) * (L + 1))) := Nat.mul_le_mul_left _ key
      _ = 3844 * (L + 1) * (m + 961) := by ring
  exact absurd (Nat.le_of_mul_le_mul_right le (by omega)) (not_le.2 hJ)

end Tiling
end Repeats
