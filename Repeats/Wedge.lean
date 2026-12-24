module

public import Repeats.Cone
public import Repeats.Near
public import Repeats.Places
public import Repeats.Turns
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The half-plane: a wedge of places whose border lies low

Take four directions in a cone of places, in the order of their angles, and a height, that is, a
linear function on the plane. Let the height of the corners be bounded above on the rays of the
first and of the third direction, and unbounded on a ray of the second and of the fourth one. Then
the triangles at the places between the first and the third direction are fenced in by triangles
that lie low. A segment from a high corner on the second ray to a high corner on the fourth ray
cannot cross the fence, so the triangle at its end is one of the triangles of the wedge. But the
place at its end lies outside the wedge, and the triangles at the places of a cone are different
(`false_of_heights`).
-/

@[expose] public section

namespace Repeats
namespace Tiling
namespace HalfPlane
open Flags
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

/-- A coordinate of a place that grows by three with the step `(1, 1)` into the half-plane and not
at all with the step `(-2, 1)`. -/
noncomputable def cA (z : ℤ × ℤ) : ℤ := H.depth (2 * z.2 + z.1)

/-- A coordinate of a place that grows by three with the step `(-2, 1)` and not at all with the
step `(1, 1)`. -/
noncomputable def cB (z : ℤ × ℤ) : ℤ := H.depth (z.2 - z.1)

theorem cA_cone (q : ℤ × ℤ) (P R : ℕ) : H.cA (H.cone q P R) = H.cA q + 3 * P := by
  unfold cA cone
  dsimp only
  rw [H.depth_eq, H.depth_eq]
  linear_combination (3 * (P : ℤ)) * H.up_mul_up

theorem cB_cone (q : ℤ × ℤ) (P R : ℕ) : H.cB (H.cone q P R) = H.cB q + 3 * R := by
  unfold cB cone
  dsimp only
  rw [H.depth_eq, H.depth_eq]
  linear_combination (3 * (R : ℤ)) * H.up_mul_up

theorem three_mul_depth (z : ℤ × ℤ) : 3 * H.depth z.2 = H.cA z + H.cB z := by
  unfold cA cB depth
  split_ifs <;> omega

theorem eq_of_cA_of_cB {z z' : ℤ × ℤ} (hA : H.cA z = H.cA z') (hB : H.cB z = H.cB z') :
    z = z' := by
  unfold cA depth at hA
  unfold cB depth at hB
  split_ifs at hA hB <;> exact Prod.ext (by omega) (by omega)

theorem abs_cA_sub_le {z z' : ℤ × ℤ} {n : ℤ} (hx : |z'.1 - z.1| ≤ n) (hy : |z'.2 - z.2| ≤ n) :
    |H.cA z' - H.cA z| ≤ 3 * n := by
  rw [abs_le] at hx hy ⊢
  unfold cA depth
  split_ifs <;> exact ⟨by omega, by omega⟩

theorem abs_cB_sub_le {z z' : ℤ × ℤ} {n : ℤ} (hx : |z'.1 - z.1| ≤ n) (hy : |z'.2 - z.2| ≤ n) :
    |H.cB z' - H.cB z| ≤ 2 * n := by
  rw [abs_le] at hx hy ⊢
  unfold cB depth
  split_ifs <;> exact ⟨by omega, by omega⟩

/-- A linear function of the place that vanishes on the ray of direction `(p, r)` from the place
with the coordinates `(a₀, b₀)`. It is positive on the side to which the rays turn. -/
noncomputable def cross (p r : ℕ) (a₀ b₀ : ℤ) (z : ℤ × ℤ) : ℤ :=
  p * (H.cB z - b₀) - r * (H.cA z - a₀)

theorem cross_cone (p r : ℕ) (a₀ b₀ : ℤ) (q : ℤ × ℤ) (t : ℕ) :
    H.cross p r a₀ b₀ (H.cone q (t * p) (t * r)) = H.cross p r a₀ b₀ q := by
  unfold cross
  rw [cA_cone, cB_cone]
  push_cast
  ring

theorem abs_cross_sub_le (p r : ℕ) (a₀ b₀ : ℤ) {z z' : ℤ × ℤ} {n : ℤ} (hx : |z'.1 - z.1| ≤ n)
    (hy : |z'.2 - z.2| ≤ n) :
    |H.cross p r a₀ b₀ z' - H.cross p r a₀ b₀ z| ≤ 3 * (p + r) * n := by
  have hn : 0 ≤ n := (abs_nonneg _).trans hx
  have hA := abs_le.1 (H.abs_cA_sub_le hx hy)
  have hB := abs_le.1 (H.abs_cB_sub_le hx hy)
  have p₀ : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  have r₀ : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have e₁ := mul_le_mul_of_nonneg_left hB.1 p₀
  have e₂ := mul_le_mul_of_nonneg_left hB.2 p₀
  have e₃ := mul_le_mul_of_nonneg_left hA.1 r₀
  have e₄ := mul_le_mul_of_nonneg_left hA.2 r₀
  have e₅ := mul_nonneg p₀ hn
  unfold cross
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A place lies on a ray of direction `(p, r)` that starts near the line `cA = a₀`. -/
theorem exists_cone_eq {p : ℕ} (hp : 0 < p) (r : ℕ) (a₀ : ℤ) (z : ℤ × ℤ)
    (hz : a₀ - 27 ≤ H.cA z) : ∃ (q : ℤ × ℤ) (t : ℕ),
      H.cone q (t * p) (t * r) = z ∧ a₀ - 27 ≤ H.cA q ∧ H.cA q < a₀ + 3 * p := by
  rcases lt_or_ge (H.cA z) a₀ with neg | nonneg
  · refine ⟨z, 0, ?_, hz, by omega⟩
    unfold cone
    simp
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = (H.cA z - a₀) / (3 * p) :=
      ⟨_, Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))⟩
    have dm := Int.emod_add_mul_ediv (H.cA z - a₀) (3 * p)
    have m₀ := Int.emod_nonneg (H.cA z - a₀) (show (3 * (p : ℤ)) ≠ 0 by omega)
    have m₁ := Int.emod_lt_of_pos (H.cA z - a₀) (show (0 : ℤ) < 3 * p by omega)
    rw [← ht] at dm
    obtain ⟨q, hq⟩ : ∃ q : ℤ × ℤ, q = (z.1 - H.up * ((t : ℤ) * p - 2 * (t * r)),
      z.2 - H.up * ((t : ℤ) * p + t * r)) := ⟨_, rfl⟩
    have e : H.cone q (t * p) (t * r) = z := by
      rw [hq]
      unfold cone
      ext <;> dsimp only <;> push_cast <;> ring
    have eA := H.cA_cone q (t * p) (t * r)
    rw [e] at eA
    push_cast at eA
    exact ⟨q, t, e, by linarith, by linarith⟩

/-- **The corners near a ray lie low** if they lie low on every parallel ray. -/
theorem exists_forall_le_of_cross (h : ℤ × ℤ → ℝ) {p : ℕ} (hp : 0 < p) (r : ℕ) (a₀ b₀ L : ℤ)
    (low : ∀ q : ℤ × ℤ, a₀ - 27 ≤ H.cA q → b₀ - (L + 27 * r) ≤ H.cB q →
      ∃ K : ℝ, ∀ t : ℕ, h (H.cone q (t * p) (t * r)) ≤ K) :
    ∃ K : ℝ, ∀ z : ℤ × ℤ, a₀ - 27 ≤ H.cA z → |H.cross p r a₀ b₀ z| ≤ L → h z ≤ K := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (ℤ × ℤ), Q = {q | a₀ - 27 ≤ H.cA q ∧ H.cA q < a₀ + 3 * p ∧
    |H.cross p r a₀ b₀ q| ≤ L} := ⟨_, rfl⟩
  have fin : Q.Finite := by
    refine Set.Finite.of_injOn (f := fun q => (H.cA q, H.cross p r a₀ b₀ q))
      (t := ((Finset.Icc (a₀ - 27) (a₀ + 3 * p) ×ˢ Finset.Icc (-L) L : Finset (ℤ × ℤ)) :
        Set (ℤ × ℤ))) ?_ ?_ (Finset.finite_toSet _)
    · intro q hq
      rw [hQ] at hq
      obtain ⟨h₁, h₂, h₃⟩ := hq
      exact Finset.mem_coe.2 (Finset.mk_mem_product (Finset.mem_Icc.2 ⟨h₁, h₂.le⟩)
        (Finset.mem_Icc.2 (abs_le.1 h₃)))
    · intro q _ q' _ e
      have eA : H.cA q = H.cA q' := congrArg Prod.fst e
      have eχ : H.cross p r a₀ b₀ q = H.cross p r a₀ b₀ q' := congrArg Prod.snd e
      unfold cross at eχ
      rw [eA] at eχ
      have eB : (p : ℤ) * (H.cB q - b₀) = p * (H.cB q' - b₀) := by linarith
      have eB' := mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega) eB
      exact H.eq_of_cA_of_cB eA (by linarith)
  have ex : ∀ q : ℤ × ℤ, ∃ K : ℝ, q ∈ Q → ∀ t : ℕ, h (H.cone q (t * p) (t * r)) ≤ K := by
    intro q
    by_cases hq : q ∈ Q
    · have hq' := hq
      rw [hQ] at hq'
      obtain ⟨h₁, -, h₃⟩ := hq'
      rw [abs_le] at h₃
      unfold cross at h₃
      have r₀ : (0 : ℤ) ≤ r := Int.natCast_nonneg r
      have m := mul_le_mul_of_nonneg_left (show (-27 : ℤ) ≤ H.cA q - a₀ by linarith) r₀
      have hB : b₀ - (L + 27 * r) ≤ H.cB q := by
        by_contra lt
        have neg : H.cB q - b₀ ≤ 0 := by linarith
        have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ p - 1 by omega) neg
        linarith
      obtain ⟨K, hK⟩ := low q h₁ hB
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h' => absurd h' hq⟩
  choose K hK using ex
  obtain ⟨M, hM⟩ := (fin.image K).bddAbove
  refine ⟨M, fun z hz hχ => ?_⟩
  obtain ⟨q, t, e, h₁, h₂⟩ := H.exists_cone_eq hp r a₀ z hz
  have hq : q ∈ Q := by
    rw [hQ]
    refine ⟨h₁, h₂, ?_⟩
    rw [← H.cross_cone p r a₀ b₀ q t, e]
    exact hχ
  rw [← e]
  exact (hK q hq t).trans (hM (Set.mem_image_of_mem K hq))

/-- A height of the corner at a place. -/
noncomputable def height (α β : ℝ) (z : ℤ × ℤ) : ℝ :=
  α * (H.pos z.1 z.2).pt.1 + β * (H.pos z.1 z.2).pt.2

/-- **No height is bounded above on the rays of the first and of the third of four directions and
unbounded on rays of the second and of the fourth one.** -/
theorem false_of_heights (α β : ℝ) {d₀ : ℤ} (hd : 20 ≤ d₀) {p₁ r₁ p₂ r₂ p₃ r₃ p₄ r₄ : ℕ}
    (hp₁ : 0 < p₁) (hp₃ : 0 < p₃) (c₁₂ : r₁ * p₂ ≤ p₁ * r₂) (c₂₃ : r₂ * p₃ ≤ p₂ * r₃)
    (c₃₄ : r₃ * p₄ < p₃ * r₄) (c₁₃ : r₁ * p₃ < p₁ * r₃)
    (low₁ : ∀ q : ℤ × ℤ, 2 * d₀ - 27 ≤ H.cA q → d₀ - 54 * (p₁ + r₁ + p₃ + r₃ : ℕ) ≤ H.cB q →
      ∃ K : ℝ, ∀ t : ℕ, H.height α β (H.cone q (t * p₁) (t * r₁)) ≤ K)
    (low₃ : ∀ q : ℤ × ℤ, 2 * d₀ - 27 ≤ H.cA q → d₀ - 54 * (p₁ + r₁ + p₃ + r₃ : ℕ) ≤ H.cB q →
      ∃ K : ℝ, ∀ t : ℕ, H.height α β (H.cone q (t * p₃) (t * r₃)) ≤ K)
    (high₂ : ∀ K : ℝ, ∃ t₁ : ℕ, ∀ t, t₁ ≤ t →
      K ≤ H.height α β (H.cone (0, H.depth d₀) (t * p₂) (t * r₂)))
    (high₄ : ∀ K : ℝ, ∃ t₁ : ℕ, ∀ t, t₁ ≤ t →
      K ≤ H.height α β (H.cone (0, H.depth d₀) (t * p₄) (t * r₄))) : False := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ((p₁ + r₁ + p₃ + r₃ : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hN] at low₁ low₃
  push_cast at hN
  have np₁ : (0 : ℤ) ≤ p₁ := Int.natCast_nonneg _
  have nr₁ : (0 : ℤ) ≤ r₁ := Int.natCast_nonneg _
  have np₃ : (0 : ℤ) ≤ p₃ := Int.natCast_nonneg _
  have nr₃ : (0 : ℤ) ≤ r₃ := Int.natCast_nonneg _
  obtain ⟨K₁, hK₁⟩ := H.exists_forall_le_of_cross (H.height α β) hp₁ r₁ (2 * d₀) d₀ (27 * N)
    fun q hA hB => low₁ q hA (by linarith)
  obtain ⟨K₃, hK₃⟩ := H.exists_forall_le_of_cross (H.height α β) hp₃ r₃ (2 * d₀) d₀ (27 * N)
    fun q hA hB => low₃ q hA (by linarith)
  obtain ⟨t₂, ht₂⟩ := high₂ (max K₁ K₃ + 1)
  obtain ⟨t₄, ht₄⟩ := high₄ (max K₁ K₃ + 1)
  have A₀ : H.cA (0, H.depth d₀) = 2 * d₀ := by
    show H.depth (2 * H.depth d₀ + 0) = 2 * d₀
    unfold depth
    split_ifs <;> omega
  have B₀ : H.cB (0, H.depth d₀) = d₀ := by
    show H.depth (H.depth d₀ - 0) = d₀
    unfold depth
    split_ifs <;> omega
  -- a place on the second ray and a place on the fourth ray
  obtain ⟨a, ha⟩ : ∃ a, a = H.cone (0, H.depth d₀) (t₂ * p₂) (t₂ * r₂) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = H.cone (0, H.depth d₀) ((t₄ + 1) * p₄) ((t₄ + 1) * r₄) := ⟨_, rfl⟩
  have aA : H.cA a = 2 * d₀ + 3 * (t₂ * p₂ : ℕ) := by rw [ha, cA_cone, A₀]
  have aB : H.cB a = d₀ + 3 * (t₂ * r₂ : ℕ) := by rw [ha, cB_cone, B₀]
  have bA : H.cA b = 2 * d₀ + 3 * ((t₄ + 1) * p₄ : ℕ) := by rw [hb, cA_cone, A₀]
  have bB : H.cB b = d₀ + 3 * ((t₄ + 1) * r₄ : ℕ) := by rw [hb, cB_cone, B₀]
  have high_a : max K₁ K₃ + 1 ≤ α * (H.pos a.1 a.2).pt.1 + β * (H.pos a.1 a.2).pt.2 := by
    rw [ha]
    exact ht₂ t₂ le_rfl
  have high_b : max K₁ K₃ + 1 ≤ α * (H.pos b.1 b.2).pt.1 + β * (H.pos b.1 b.2).pt.2 := by
    rw [hb]
    exact ht₄ (t₄ + 1) (Nat.le_succ _)
  -- the wedge between the first and the third direction
  obtain ⟨W, hW⟩ : ∃ W : ℤ × ℤ → Prop, ∀ z, W z ↔
      0 ≤ H.cross p₁ r₁ (2 * d₀) d₀ z ∧ H.cross p₃ r₃ (2 * d₀) d₀ z ≤ 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  have Wa : W a := by
    rw [hW]
    unfold cross
    rw [aA, aB]
    push_cast
    have e₁ : (r₁ : ℤ) * p₂ ≤ p₁ * r₂ := by exact_mod_cast c₁₂
    have e₂ : (r₂ : ℤ) * p₃ ≤ p₂ * r₃ := by exact_mod_cast c₂₃
    have m₁ := mul_nonneg (Int.natCast_nonneg t₂) (sub_nonneg.2 e₁)
    have m₂ := mul_nonneg (Int.natCast_nonneg t₂) (sub_nonneg.2 e₂)
    exact ⟨by linarith, by linarith⟩
  have nWb : ¬W b := by
    rw [hW]
    unfold cross
    rw [bA, bB]
    push_cast
    have e : (r₃ : ℤ) * p₄ < p₃ * r₄ := by exact_mod_cast c₃₄
    have m := mul_pos (show (0 : ℤ) < t₄ + 1 by omega) (sub_pos.2 e)
    intro h
    linarith [h.2]
  have inW : ∀ z, W z → 2 * d₀ ≤ H.cA z ∧ d₀ ≤ H.cB z := by
    intro z hz
    rw [hW] at hz
    obtain ⟨h₁, h₃⟩ := hz
    unfold cross at h₁ h₃
    have D : (r₁ : ℤ) * p₃ < p₁ * r₃ := by exact_mod_cast c₁₃
    constructor
    · by_contra neg
      have e₁ := mul_nonneg np₃ h₁
      have e₂ := mul_nonpos_of_nonneg_of_nonpos np₁ h₃
      have e₃ := mul_pos (sub_pos.2 D) (show 0 < 2 * d₀ - H.cA z by linarith)
      linarith
    · by_contra neg
      have e₁ := mul_nonneg nr₃ h₁
      have e₂ := mul_nonpos_of_nonneg_of_nonpos nr₁ h₃
      have e₃ := mul_pos (sub_pos.2 D) (show 0 < d₀ - H.cB z by linarith)
      linarith
  -- a segment between the two corners meets only triangles of the wedge
  have step : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ i ∈ {j | ∃ z, W z ∧ (H.pos z.1 z.2).tile = j}, ∀ j,
      T.Mem i ((H.pos a.1 a.2).pt + s • ((H.pos b.1 b.2).pt - (H.pos a.1 a.2).pt)) →
      T.Mem j ((H.pos a.1 a.2).pt + s • ((H.pos b.1 b.2).pt - (H.pos a.1 a.2).pt)) →
      j ∈ {j | ∃ z, W z ∧ (H.pos z.1 z.2).tile = j} := by
    rintro s hs₀ hs₁ _ ⟨z, zW, rfl⟩ j hi hj
    obtain ⟨zA, zB⟩ := inW z zW
    have zd := H.three_mul_depth z
    obtain ⟨x', y', hx, hy, rfl⟩ := H.exists_near (fun y hy => by
      have := H.le_depth (y := z.2) (b := y) (n := 8) (by exact_mod_cast hy)
      omega) hi hj
    by_cases hW' : W (x', y')
    · exact ⟨(x', y'), hW', rfl⟩
    exfalso
    rw [abs_le] at hx hy
    -- the corners of this triangle lie low
    have low : ∀ cx cy : ℤ, |cx - z.1| ≤ 9 → |cy - z.2| ≤ 9 → |cx - x'| ≤ 1 → |cy - y'| ≤ 1 →
        H.height α β (cx, cy) ≤ max K₁ K₃ := by
      intro cx cy h₁ h₂ h₃ h₄
      have gA := abs_le.1 (H.abs_cA_sub_le (z := z) (z' := (cx, cy)) h₁ h₂)
      rw [hW] at zW
      rw [hW, not_and_or, not_le, not_le] at hW'
      rcases hW' with neg | pos
      · have g₁ := abs_le.1 (H.abs_cross_sub_le p₁ r₁ (2 * d₀) d₀ (z := z) (z' := (cx, cy)) h₁ h₂)
        have g₂ := abs_le.1 (H.abs_cross_sub_le p₁ r₁ (2 * d₀) d₀ (z := (x', y'))
          (z' := (cx, cy)) h₃ h₄)
        exact (hK₁ (cx, cy) (by linarith) (abs_le.2 ⟨by linarith [zW.1], by linarith⟩)).trans
          (le_max_left _ _)
      · have g₁ := abs_le.1 (H.abs_cross_sub_le p₃ r₃ (2 * d₀) d₀ (z := z) (z' := (cx, cy)) h₁ h₂)
        have g₂ := abs_le.1 (H.abs_cross_sub_le p₃ r₃ (2 * d₀) d₀ (z := (x', y'))
          (z' := (cx, cy)) h₃ h₄)
        exact (hK₃ (cx, cy) (by linarith) (abs_le.2 ⟨by linarith, by linarith [zW.2]⟩)).trans
          (le_max_right _ _)
    have dy := H.le_depth (y := z.2) (b := y') (n := 8) (abs_le.2 ⟨by push_cast; omega, by
      push_cast; omega⟩)
    have dy' := H.le_depth (y := z.2) (b := y' - 1) (n := 9) (abs_le.2 ⟨by push_cast; omega, by
      push_cast; omega⟩)
    push_cast at dy dy'
    have e₂ : (T.s (T.s (H.pos x' y'))).pt = (H.pos (x' - 1) y').pt :=
      H.pt_s_inv_pos (by omega) x'
    have top := height_le_of_mem hj α β
      (low x' y' (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
        (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩))
      (by
        rw [H.pt_s_pos (by omega) x']
        exact low (x' - 1) (y' + 1) (abs_le.2 ⟨by omega, by omega⟩)
          (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
          (abs_le.2 ⟨by omega, by omega⟩))
      (by
        rw [e₂]
        exact low (x' - 1) y' (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
          (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩))
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] at top
    have m₁ := mul_nonneg (sub_nonneg.2 hs₁) (sub_nonneg.2 high_a)
    have m₂ := mul_nonneg hs₀ (sub_nonneg.2 high_b)
    linarith
  have e₀ : (H.pos a.1 a.2).pt + (0 : ℝ) • ((H.pos b.1 b.2).pt - (H.pos a.1 a.2).pt) =
      (H.pos a.1 a.2).pt := by rw [zero_smul, add_zero]
  have e₁ : (H.pos a.1 a.2).pt + (1 : ℝ) • ((H.pos b.1 b.2).pt - (H.pos a.1 a.2).pt) =
      (H.pos b.1 b.2).pt := by
    rw [one_smul]
    abel
  obtain ⟨z, zW, e⟩ := all_on_segment (A := {j | ∃ z, W z ∧ (H.pos z.1 z.2).tile = j})
    (H.pos a.1 a.2).pt ((H.pos b.1 b.2).pt - (H.pos a.1 a.2).pt) zero_le_one step ⟨a, Wa, rfl⟩
    (by rw [e₀]; exact mem_pt _) (j := (H.pos b.1 b.2).tile) (by rw [e₁]; exact mem_pt _)
  obtain ⟨zA, zB⟩ := inW z zW
  have inj := H.tile_injective_of_cone (x₁ := z.1) (y₁ := z.2) (x₂ := b.1) (y₂ := b.2)
    (show 5 ≤ H.cA z by omega) (show 4 ≤ H.cB z by omega) (show 5 ≤ H.cA b by omega)
    (show 4 ≤ H.cB b by omega) e
  obtain rfl : z = b := Prod.ext inj.1 inj.2
  exact nWb zW

end HalfPlane
end Tiling
end Repeats
