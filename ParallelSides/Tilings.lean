module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Tilings in which all tiles are related

`related_of_cover`: the plane minus a countable set is connected. So if tiles that have a common
point outside a countable set are related, then all tiles are related. It is used with the corners
of polygons as the countable set and with parallel sides as the relation.

`locallyFinite_of_fat`: tiles that are not too small and not too thin are locally finite.
-/

@[expose] public section

namespace PlaneTilings

open Set Metric Module

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ι → Set E}

/-- Convex tiles with disjoint interiors are locally finite if each contains a ball of radius
`r i ≥ ρ > 0` and lies in the concentric ball of radius `C * r i`. -/
theorem locallyFinite_of_fat [ProperSpace E] {c : ι → E} {r : ι → ℝ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hr : ∀ i, ρ ≤ r i) (convex : ∀ i, Convex ℝ (F i)) (inner : ∀ i, ball (c i) (r i) ⊆ F i)
    (outer : ∀ i, F i ⊆ closedBall (c i) (C * r i))
    (disjoint : Pairwise fun i j ↦ Disjoint (interior (F i)) (interior (F j))) :
    LocallyFinite F := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
  -- a tile near `x` contains a ball of radius `ρ` near `x`
  have key : ∀ i, (F i ∩ ball x 1).Nonempty →
      ∃ m ∈ closedBall x (1 + C * ρ), ball m ρ ⊆ F i := by
    rintro i ⟨q, hq, hqx⟩
    have hri : 0 < r i := hρ.trans_le (hr i)
    obtain ⟨t, ht⟩ : ∃ t, t = ρ / r i := ⟨_, rfl⟩
    have ht0 : 0 < t := ht ▸ div_pos hρ hri
    have ht1 : t ≤ 1 := ht ▸ (div_le_one hri).2 (hr i)
    have htr : t * r i = ρ := by rw [ht, div_mul_cancel₀ _ hri.ne']
    have hqc := outer i hq
    rw [mem_closedBall, dist_eq_norm] at hqc
    rw [mem_ball, dist_eq_norm] at hqx
    refine ⟨q + t • (c i - q), ?_, fun z hz ↦ ?_⟩
    · rw [mem_closedBall, dist_eq_norm,
        show q + t • (c i - q) - x = (q - x) + t • (c i - q) by abel]
      refine (norm_add_le _ _).trans (add_le_add hqx.le ?_)
      rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev, ← htr]
      nlinarith
    · have hw : q + t⁻¹ • (z - q) ∈ F i := by
        refine inner i ?_
        rw [mem_ball, dist_eq_norm] at hz ⊢
        have e : q + t⁻¹ • (z - q) - c i = t⁻¹ • (z - (q + t • (c i - q))) := by
          have : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne'
          rw [smul_sub, smul_sub, smul_add, smul_smul, this]
          module
        rw [e, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_lt_iff₀ ht0, htr]
        exact hz
      have := convex i hq hw (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
      have e : (1 - t) • q + t • (q + t⁻¹ • (z - q)) = z := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne']
        module
      rwa [e] at this
  choose! m hm hmF using key
  obtain ⟨T, -, hT, hcov⟩ := (isCompact_closedBall x (1 + C * ρ)).finite_cover_balls (half_pos hρ)
  have near : ∀ i, (F i ∩ ball x 1).Nonempty → ∃ y ∈ T, m i ∈ ball y (ρ / 2) := fun i hi ↦ by
    simpa only [mem_iUnion, exists_prop] using hcov (hm i hi)
  choose! g hgT hg using near
  refine Set.Finite.of_injOn (f := g) hgT (fun i hi j hj hij ↦ ?_) hT
  by_contra hne
  have h₁ := hg i hi
  have h₂ := hg j hj
  rw [← hij] at h₂
  have h₃ : m i ∈ ball (m j) ρ := by
    rw [mem_ball] at h₁ h₂ ⊢
    linarith [dist_triangle_right (m i) (m j) (g i)]
  exact Set.disjoint_left.1 (disjoint hne) (interior_maximal (hmF i hi) isOpen_ball
    (mem_ball_self hρ)) (interior_maximal (hmF j hj) isOpen_ball h₃)

/-- If tiles that share a point outside the countable set `V` are related, all tiles are. -/
theorem related_of_cover (hE : 1 < Module.rank ℝ E) (closed : ∀ i, IsClosed (F i))
    (finite : LocallyFinite F) (cover : ⋃ i, F i = univ) (inner : ∀ i, (interior (F i)).Nonempty)
    {V : Set E} (hV : V.Countable) {r : ι → ι → Prop} (refl : ∀ i, r i i)
    (trans : ∀ i j k, r i j → r j k → r i k)
    (meet : ∀ i j p, p ∈ F i → p ∈ F j → p ∉ V → r i j) (i j : ι) : r i j := by
  by_contra hij
  have big : ∀ k, (Vᶜ ∩ F k).Nonempty := fun k ↦ by
    have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hE)
    obtain ⟨p, hp, hpV⟩ := (hV.dense_compl ℝ).inter_open_nonempty _ isOpen_interior (inner k)
    exact ⟨p, hpV, interior_subset hp⟩
  have union (s : Set ι) : IsClosed (⋃ k : s, F k) :=
    (finite.comp_injective Subtype.val_injective).isClosed_iUnion fun k ↦ closed k
  obtain ⟨p, hpV, hp, hp'⟩ := isPreconnected_closed_iff.1
    (hV.isConnected_compl_of_one_lt_rank hE).isPreconnected _ _
    (union {k | r i k}) (union {k | ¬ r i k})
    (fun p _ ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (cover ▸ mem_univ p)
      by_cases h : r i k
      · exact .inl (mem_iUnion.2 ⟨⟨k, h⟩, hk⟩)
      · exact .inr (mem_iUnion.2 ⟨⟨k, h⟩, hk⟩))
    ((big i).mono (inter_subset_inter_right _ (subset_iUnion_of_subset ⟨i, refl i⟩ le_rfl)))
    ((big j).mono (inter_subset_inter_right _ (subset_iUnion_of_subset ⟨j, hij⟩ le_rfl)))
  obtain ⟨⟨a, ha⟩, hpa⟩ := mem_iUnion.1 hp
  obtain ⟨⟨b, hb⟩, hpb⟩ := mem_iUnion.1 hp'
  exact hb (trans _ _ _ ha (meet a b p hpa hpb hpV))

/-! ### Convex polygons -/

variable {κ κ' : Type*}

/-- The points `p` with `b k ≤ a k p` for all `k`. -/
def polygon (a : κ → E →L[ℝ] ℝ) (b : κ → ℝ) : Set E := {p | ∀ k, b k ≤ a k p}

/-- The points of the polygon that lie on two of its sides. -/
def corners (a : κ → E →L[ℝ] ℝ) (b : κ → ℝ) : Set E :=
  {p ∈ polygon a b | ∃ k l, k ≠ l ∧ a k p = b k ∧ a l p = b l}

variable {a : κ → E →L[ℝ] ℝ} {b : κ → ℝ} {a' : κ' → E →L[ℝ] ℝ} {b' : κ' → ℝ}

theorem isClosed_polygon : IsClosed (polygon a b) := by
  simp only [polygon, ofPred_forall]
  exact isClosed_iInter fun k ↦ isClosed_le continuous_const (a k).continuous

theorem convex_polygon : Convex ℝ (polygon a b) := by
  simp only [polygon, ofPred_forall]
  exact convex_iInter fun k ↦ convex_halfSpace_ge (a k).isLinear (b k)

theorem mem_interior_polygon [Finite κ] {p : E} (h : ∀ k, b k < a k p) :
    p ∈ interior (polygon a b) := by
  have sub : {p | ∀ k, b k < a k p} ⊆ polygon a b := fun q hq k ↦ (hq k).le
  refine interior_maximal sub ?_ h
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (a k).continuous

/-- Two half-planes through one point whose interiors are disjoint are opposite. -/
theorem opposite_of_disjoint {f g : E →L[ℝ] ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ∀ d, 0 < f d → ¬ 0 < g d) : ∃ c : ℝ, 0 < c ∧ g = -(c • f) := by
  obtain ⟨u, hu⟩ : ∃ u, f u = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra! H
      exact hf (ContinuousLinearMap.ext H)
    exact ⟨(f v)⁻¹ • v, by simp [hv]⟩
  have key : ∀ v, g v = g u * f v := by
    intro v
    by_contra hv
    have hw : g v - f v * g u ≠ 0 := fun e ↦ hv (by linarith)
    refine h (u + ((1 - g u) / (g v - f v * g u)) • (v - f v • u)) ?_ ?_
    · simp [hu]
    · simp [div_mul_cancel₀ _ hw]
  have hle : g u ≤ 0 := not_lt.1 (h u (by simp [hu]))
  have hne : g u ≠ 0 := fun e ↦ hg (ContinuousLinearMap.ext fun v ↦ by simp [key v, e])
  exact ⟨-g u, by simpa using lt_of_le_of_ne hle hne,
    ContinuousLinearMap.ext fun v ↦ by simp [key v]⟩

/-- A direction that leads away from all sides through `p` leads into the interior. -/
theorem eventually_mem_interior [Finite κ] {p d : E} (hp : p ∈ polygon a b)
    (hd : ∀ k, a k p = b k → 0 < a k d) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), p + t • d ∈ interior (polygon a b) := by
  have : ∀ k, ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), b k < a k (p + t • d) := by
    intro k
    rcases (hp k).eq_or_lt with e | hlt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have := mul_pos (mem_Ioi.1 ht) (hd k e.symm)
      simp only [map_add, map_smul, smul_eq_mul]
      linarith
    · have hcont : Continuous fun t : ℝ ↦ a k (p + t • d) := by fun_prop
      exact nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hlt)))
  filter_upwards [Filter.eventually_all.2 this] with t ht using mem_interior_polygon ht

/-- Two polygons without common interior points that share a point which is a corner of neither have
opposite sides there. -/
theorem exists_opposite [Finite κ] [Finite κ'] (ha : ∀ k, a k ≠ 0) (ha' : ∀ k, a' k ≠ 0)
    (disjoint : Disjoint (interior (polygon a b)) (interior (polygon a' b'))) {p : E}
    (hp : p ∈ polygon a b) (hp' : p ∈ polygon a' b') (hc : p ∉ corners a b)
    (hc' : p ∉ corners a' b') : ∃ k l, ∃ c : ℝ, 0 < c ∧ a' l = -(c • a k) := by
  -- no direction leads into both interiors
  have key : ∀ d, (∀ k, a k p = b k → 0 < a k d) → ¬ ∀ k, a' k p = b' k → 0 < a' k d := by
    intro d hd hd'
    obtain ⟨t, ht, ht'⟩ := ((eventually_mem_interior hp hd).and
      (eventually_mem_interior hp' hd')).exists
    exact Set.disjoint_left.1 disjoint ht ht'
  have one : ∀ k l, a k p = b k → a l p = b l → k = l := fun k l hk hl ↦ by
    by_contra hkl
    exact hc ⟨hp, k, l, hkl, hk, hl⟩
  have one' : ∀ k l, a' k p = b' k → a' l p = b' l → k = l := fun k l hk hl ↦ by
    by_contra hkl
    exact hc' ⟨hp', k, l, hkl, hk, hl⟩
  have pos : ∀ {f : E →L[ℝ] ℝ}, f ≠ 0 → ∃ d, 0 < f d := fun {f} hf ↦ by
    by_contra! H
    refine hf (ContinuousLinearMap.ext fun v ↦ le_antisymm (H v) ?_)
    simpa using H (-v)
  by_cases h : ∃ k, a k p = b k
  · obtain ⟨k, hk⟩ := h
    by_cases h' : ∃ l, a' l p = b' l
    · obtain ⟨l, hl⟩ := h'
      refine ⟨k, l, opposite_of_disjoint (ha k) (ha' l) fun d hd hd' ↦ key d ?_ ?_⟩
      · exact fun m hm ↦ one k m hk hm ▸ hd
      · exact fun m hm ↦ one' l m hl hm ▸ hd'
    · obtain ⟨d, hd⟩ := pos (ha k)
      exact absurd (fun m hm ↦ absurd ⟨m, hm⟩ h') (key d fun m hm ↦ one k m hk hm ▸ hd)
  · by_cases h' : ∃ l, a' l p = b' l
    · obtain ⟨l, hl⟩ := h'
      obtain ⟨d, hd⟩ := pos (ha' l)
      exact absurd (fun m hm ↦ one' l m hl hm ▸ hd) (key d fun m hm ↦ absurd ⟨m, hm⟩ h)
    · exact absurd (fun m hm ↦ absurd ⟨m, hm⟩ h') (key 0 fun m hm ↦ absurd ⟨m, hm⟩ h)

end PlaneTilings
