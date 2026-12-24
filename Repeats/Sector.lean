module

public import Repeats.Double
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The half-plane: the sides grow at most like a power of the depth

In a sector `|x| ≤ s · depth` of the half-plane, the triangles at the places of a square whose
radius is a tenth of its depth lie within `2 C · depth ^ D` of the corner at its centre
(`exists_within`). So the sides are at most `2 C · depth ^ D` (`exists_abs_val_le`).

The proof goes from a place at the depth `d'` to the places at the depth `d = d' + d / (20 s)`
that are at most `d / 20` columns away: twice the radius, a new centre, twice the radius. This
costs a constant factor, and `d` grows by a constant factor too.
-/

@[expose] public section

namespace Repeats

/-- From `2 a ^ (a + 1) ≤ (a + 1) ^ (a + 1)`. -/
theorem two_mul_pow_le {a d d' : ℕ} (ha : 1 ≤ a) (h : (a + 1) * d' ≤ a * d) :
    2 * d' ^ (a + 1) ≤ d ^ (a + 1) := by
  have bern : ∀ k, (a + k) * a ^ k ≤ a * (a + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (a + 1) * ((a + k) * a ^ k) = (a + (k + 1)) * a ^ (k + 1) + k * a ^ k := by ring
      calc (a + (k + 1)) * a ^ (k + 1) ≤ (a + 1) * ((a + k) * a ^ k) := by
            rw [e]
            exact Nat.le_add_right _ _
        _ ≤ (a + 1) * (a * (a + 1) ^ k) := Nat.mul_le_mul_left _ ih
        _ = a * (a + 1) ^ (k + 1) := by ring
  have two : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := by
    refine Nat.le_of_mul_le_mul_left (c := a) ?_ (by omega)
    calc a * (2 * a ^ (a + 1)) ≤ (a + (a + 1)) * a ^ (a + 1) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ a * (a + 1) ^ (a + 1) := bern (a + 1)
  refine Nat.le_of_mul_le_mul_left (c := a ^ (a + 1)) ?_ (pow_pos (by omega) _)
  calc a ^ (a + 1) * (2 * d' ^ (a + 1)) = 2 * a ^ (a + 1) * d' ^ (a + 1) := by ring
    _ ≤ (a + 1) ^ (a + 1) * d' ^ (a + 1) := Nat.mul_le_mul_right _ two
    _ = ((a + 1) * d') ^ (a + 1) := by rw [mul_pow]
    _ ≤ (a * d) ^ (a + 1) := Nat.pow_le_pow_left h _
    _ = a ^ (a + 1) * d ^ (a + 1) := by rw [mul_pow]

theorem mul_pow_le {a d d' E K : ℕ} (ha : 1 ≤ a) (h : (a + 1) * d' ≤ a * d) (hK : K ≤ 2 ^ E) :
    K * d' ^ ((a + 1) * E) ≤ d ^ ((a + 1) * E) := by
  calc K * d' ^ ((a + 1) * E) ≤ 2 ^ E * d' ^ ((a + 1) * E) := Nat.mul_le_mul_right _ hK
    _ = (2 * d' ^ (a + 1)) ^ E := by rw [mul_pow, ← pow_mul]
    _ ≤ (d ^ (a + 1)) ^ E := Nat.pow_le_pow_left (two_mul_pow_le ha h) _
    _ = d ^ ((a + 1) * E) := by rw [← pow_mul]

/-- A step of the triangular grid has size one. -/
theorem le_size_smul_u {n : ℝ} (hn : 0 ≤ n) (d : ZMod 6) : n ≤ size (n • u d) := by
  have key : ∀ d : ZMod 6, (ux d).natAbs = 1 ∨ (uy d).natAbs = 1 := by decide +kernel
  have one : ∀ α : ℤ, α.natAbs = 1 → |n * (α : ℝ)| = n := fun α h => by
    rw [abs_mul, abs_of_nonneg hn, ← Int.cast_abs, Int.abs_eq_natAbs, h]
    simp
  rcases key d with h | h
  · exact (one _ h).ge.trans (le_max_left _ _)
  · exact (one _ h).ge.trans (le_max_right _ _)

namespace Tiling
namespace HalfPlane
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

theorem abs_depth_sub (a b : ℤ) : |H.depth a - H.depth b| = |a - b| := by
  unfold depth
  split_ifs
  · rfl
  · rw [neg_sub_neg, abs_sub_comm]

/-- The triangles at finitely many places lie within a bounded distance of each other. -/
theorem exists_within_box (M : ℕ) : ∃ A : ℕ, ∀ p ∈ box 0 0 M, ∀ q ∈ box 0 0 M, ∀ z,
    T.Mem (H.pos q.1 q.2).tile z → size (z - (H.pos p.1 p.2).pt) ≤ 2 * A := by
  classical
  obtain ⟨B, hB⟩ := Finset.exists_le ((box 0 0 M ×ˢ box 0 0 M).image
    fun pq : (ℤ × ℤ) × ℤ × ℤ => size ((H.pos pq.2.1 pq.2.2).pt - (H.pos pq.1.1 pq.1.2).pt) +
      T.side (H.pos pq.2.1 pq.2.2).tile)
  refine ⟨⌈B⌉₊, fun p hp q hq z hz => ?_⟩
  have h₁ := size_sub_le_add (mem_pt (H.pos q.1 q.2)) hz (H.pos p.1 p.2).pt
  have h₂ := hB _ (Finset.mem_image.2 ⟨(p, q), Finset.mk_mem_product hp hq, rfl⟩)
  have h₃ := Nat.le_ceil B
  have h₄ : (0 : ℝ) ≤ ⌈B⌉₊ := Nat.cast_nonneg _
  linarith

/-- **A step**: twice the radius, a new centre, twice the radius. -/
theorem within_step {x y x' y' : ℤ} {r h J : ℕ} (hr : 3844 ≤ r) (hJ : 50000 ≤ J) (hh : 2 ≤ h)
    (hx : |x - x'| ≤ r) (hy : |y - y'| ≤ r) (deep' : ∀ b, |b - y'| ≤ 9 * r → 3 ≤ H.depth b)
    (deep : ∀ b, |b - y| ≤ 9 * r → 3 ≤ H.depth b) (near : H.Within x' y' r h) :
    H.Within x y (2 * r) (2 * 4 ^ (6 * J) * h) := by
  have w₁ := H.within_double hr hJ hh deep' near
  obtain ⟨B, hB⟩ : ∃ B, B = 4 ^ (3 * J) * h := ⟨_, rfl⟩
  rw [← hB] at w₁
  have hB₂ : 2 ≤ 2 * B := by
    have : h ≤ B := hB ▸ Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
    omega
  rw [abs_le] at hx hy
  have mem : ∀ q ∈ box x y r, q ∈ box x' y' (2 * r) := by
    intro q hq
    simp only [box, Finset.mem_product, Finset.mem_Icc] at hq ⊢
    push_cast
    omega
  have centre := w₁ (x, y) (mem _ (Finset.mk_mem_product (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩))) _ (mem_pt (H.pos x y))
  have w₂ : H.Within x y r (2 * B) := by
    intro q hq z hz
    have h₁ := w₁ q (mem q hq) z hz
    have h₂ := size_add_le (z - (H.pos x' y').pt) ((H.pos x' y').pt - (H.pos x y).pt)
    rw [sub_add_sub_cancel, size_sub_comm (H.pos x' y').pt] at h₂
    push_cast
    linarith
  have w₃ := H.within_double hr hJ hB₂ deep w₂
  have e : 4 ^ (3 * J) * (2 * B) = 2 * 4 ^ (6 * J) * h := by
    rw [hB]
    ring
  rwa [e] at w₃

/-- **Squares in a sector.** -/
theorem exists_within (s : ℕ) : ∃ C D d₀ : ℕ, ∀ (d : ℕ) (x y : ℤ), d₀ ≤ d → H.depth y = d →
    |x| ≤ s * d → H.Within x y (2 * (d / 20)) (C * d ^ D) := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 50000 ≤ J := ⟨50000, le_rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s + 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 40 * σ := ⟨40 * σ - 1, by omega⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 12 * J + 1 := ⟨_, rfl⟩
  have hK : 2 * 4 ^ (6 * J) ≤ 2 ^ E := by
    have e : (4 : ℕ) ^ (6 * J) = 2 ^ (12 * J) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
      congr 1
      ring
    rw [hE, e, pow_succ, mul_comm]
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = 80000 + 40 * σ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ := H.exists_within_box ((σ + 2) * d₁)
  have claim : ∀ (d : ℕ) (x y : ℤ), 40000 ≤ d → H.depth y = d → |x| ≤ σ * d →
      H.Within x y (2 * (d / 20)) ((A + 2) * d ^ ((a + 1) * E)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x y hd hy hx
      rw [abs_le] at hx
      by_cases small : d < d₁
      · -- finitely many places
        intro q hq z hz
        have hy' : y = d ∨ y = -d := by
          unfold depth at hy
          split_ifs at hy <;> omega
        have h₁ : (σ : ℤ) * d ≤ σ * d₁ := by exact_mod_cast Nat.mul_le_mul_left σ small.le
        have h₂ : (((σ + 2) * d₁ : ℕ) : ℤ) = σ * d₁ + 2 * d₁ := by
          push_cast
          ring
        simp only [box, Finset.mem_product, Finset.mem_Icc] at hq
        have b := hA (x, y) (Finset.mk_mem_product (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
          (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) q (Finset.mk_mem_product
          (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) z hz
        have one : 1 ≤ d ^ ((a + 1) * E) := Nat.one_le_pow _ _ (by omega)
        have le : A ≤ (A + 2) * d ^ ((a + 1) * E) :=
          (Nat.le_add_right A 2).trans (Nat.le_mul_of_pos_right _ one)
        have le' : (A : ℝ) ≤ ((A + 2) * d ^ ((a + 1) * E) : ℕ) := by exact_mod_cast le
        linarith
      · -- from the depth `d - d / (20 σ)`
        obtain ⟨δ, hδ⟩ : ∃ δ, δ = d / (20 * σ) := ⟨_, rfl⟩
        obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = d % (20 * σ) := ⟨_, rfl⟩
        obtain ⟨d', hd'⟩ : ∃ d', d' = d - δ := ⟨_, rfl⟩
        have hσδ : σ * δ ≤ d / 20 := by
          rw [hδ, ← Nat.div_div_eq_div_mul, mul_comm]
          exact Nat.div_mul_le_self _ _
        have hδ₁ : δ ≤ σ * δ := Nat.le_mul_of_pos_left _ (by omega)
        have hδ₀ : 1 ≤ δ := by
          rw [hδ]
          exact Nat.div_pos (by omega) (by omega)
        have mod := Nat.div_add_mod d (20 * σ)
        have modlt := Nat.mod_lt d (show 0 < 20 * σ by omega)
        rw [← hδ, ← hρ] at mod
        rw [← hρ] at modlt
        have e₁ : 40 * σ * d = 40 * σ * d' + 2 * (20 * σ * δ) := by
          have : d = d' + δ := by omega
          rw [this]
          ring
        have step : (a + 1) * d' ≤ a * d := by
          have e₃ : a * d = 40 * σ * d - d := by
            rw [← ha, Nat.add_mul, one_mul, Nat.add_sub_cancel]
          rw [ha, e₃]
          omega
        have e₂ : (σ : ℤ) * d = σ * d' + σ * δ := by
          have : d = d' + δ := by omega
          rw [this]
          push_cast
          ring
        have hr : 9 * (2 * (d' / 20)) + 3 ≤ d' := by omega
        obtain ⟨x', l₁, l₂, l₃, l₄⟩ : ∃ x' : ℤ, -(σ * d' : ℤ) ≤ x' ∧ x' ≤ σ * d' ∧
            x - σ * δ ≤ x' ∧ x' ≤ x + σ * δ := by
          have pos : (0 : ℤ) ≤ σ * d' := by positivity
          have pos' : (0 : ℤ) ≤ σ * δ := by positivity
          rcases le_total x (-(σ * d' : ℤ)) with c | c
          · exact ⟨-(σ * d'), le_rfl, by omega, by omega, by omega⟩
          · rcases le_total x (σ * d' : ℤ) with c' | c'
            · exact ⟨x, c, c', by omega, by omega⟩
            · exact ⟨σ * d', by omega, le_rfl, by omega, by omega⟩
        have hσδ' : (σ : ℤ) * δ ≤ (2 * (d' / 20) : ℕ) := by
          exact_mod_cast (by omega : σ * δ ≤ 2 * (d' / 20))
        have ey : y = H.depth d := by rw [← hy, H.depth_depth]
        have dy : |y - H.depth d'| ≤ (2 * (d' / 20) : ℕ) := by
          rw [ey, H.abs_depth_sub]
          exact abs_le.2 ⟨by omega, by omega⟩
        have deepAt : ∀ (v : ℤ) (e : ℕ), H.depth v = e → d' ≤ e → ∀ b,
            |b - v| ≤ 9 * ((2 * (d' / 20) : ℕ) : ℤ) → 3 ≤ H.depth b := by
          intro v e hv he b hb
          have := H.le_depth (n := 9 * (2 * (d' / 20))) (by exact_mod_cast hb)
          rw [hv] at this
          omega
        have w := H.within_step (x := x) (y := y) (r := 2 * (d' / 20)) (by omega) hJ
          (show 2 ≤ (A + 2) * d' ^ ((a + 1) * E) from
            (Nat.le_add_left 2 A).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))))
          (abs_le.2 ⟨by omega, by omega⟩) dy (deepAt _ d' (H.depth_depth _) le_rfl)
          (deepAt y d hy (by omega))
          (ih d' (by omega) x' (H.depth d') (by omega) (H.depth_depth _) (abs_le.2 ⟨l₁, l₂⟩))
        refine w.mono (by omega) ?_
        calc 2 * 4 ^ (6 * J) * ((A + 2) * d' ^ ((a + 1) * E))
            = (A + 2) * (2 * 4 ^ (6 * J) * d' ^ ((a + 1) * E)) := by ring
          _ ≤ (A + 2) * d ^ ((a + 1) * E) :=
            Nat.mul_le_mul_left _ (mul_pow_le (by omega) step hK)
  refine ⟨A + 2, (a + 1) * E, 40000, fun d x y hd hy hx => claim d x y hd hy (hx.trans ?_)⟩
  exact_mod_cast Nat.mul_le_mul_right d (by omega : s ≤ σ)

/-- **The sides grow at most like a power of the depth.** -/
theorem exists_abs_val_le (s : ℕ) : ∃ C D d₀ : ℕ, ∀ (d : ℕ) (x y : ℤ), d₀ ≤ d → H.depth y = d →
    |x| ≤ s * d → |H.val x y| ≤ C * d ^ D := by
  obtain ⟨C, D, d₀, h⟩ := H.exists_within s
  refine ⟨2 * C, D, d₀, fun d x y hd hy hx => ?_⟩
  have mem : T.Mem (H.pos x y).tile (T.s (H.pos x y)).pt := by
    have := mem_pt (T.s (H.pos x y))
    rwa [tile_s] at this
  have w := h d x y hd hy hx (x, y) (Finset.mk_mem_product (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) _ mem
  have e : (T.s (H.pos x y)).pt - (H.pos x y).pt =
      (T.side (H.pos x y).tile : ℝ) • u (H.pos x y).dir := add_sub_cancel_left _ _
  rw [e] at w
  have le := (le_size_smul_u (Nat.cast_nonneg _) _).trans w
  have le' : T.side (H.pos x y).tile ≤ 2 * (C * d ^ D) := by exact_mod_cast le
  rw [val, Int.abs_eq_natAbs, natAbs_a]
  exact_mod_cast le'.trans_eq (mul_assoc 2 C _).symm

end HalfPlane
end Tiling
end Repeats
