module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Equilateral triangles in oblique coordinates

The plane is `ℂ`. With `ω = 1/2 + (√3/2) i`, every point is `u + v ω` for unique real `u`, `v`. In
these coordinates the triangles `up p n` and `down q n` are the two halves of a square, cut along a
diagonal. This turns a tiling by squares into a tiling by triangles.
-/

@[expose] public section

namespace Triangles
open Set

/-- The point `1/2 + (√3/2) i`, a vertex of the equilateral triangle on `0`, `1`. -/
noncomputable def ω : ℂ := ⟨1 / 2, √3 / 2⟩

/-- The closed equilateral triangle of side `n` that points up, with lower left corner `p`. -/
noncomputable def up (p : ℂ) (n : ℕ) : Set ℂ := convexHull ℝ {p, p + n, p + n * ω}

/-- The closed equilateral triangle of side `n` that points down, with upper right corner `q`. -/
noncomputable def down (q : ℂ) (n : ℕ) : Set ℂ := convexHull ℝ {q, q - n, q - n * ω}

theorem norm_ω : ‖ω‖ = 1 := by
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
  simp only [ω]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem norm_one_sub_ω : ‖1 - ω‖ = 1 := by
  have h : 1 - ω = ⟨1 / 2, -(√3 / 2)⟩ := by
    apply Complex.ext <;> simp [ω]
    norm_num
  rw [h, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The three corners of `up p n` have distance `n` from each other. -/
theorem up_equilateral (p : ℂ) (n : ℕ) : dist p (p + n) = n ∧ dist p (p + n * ω) = n ∧
    dist (p + n) (p + n * ω) = n := by
  have e : p + n - (p + n * ω) = n * (1 - ω) := by ring
  refine ⟨by simp, by simp [norm_ω], ?_⟩
  rw [dist_eq_norm, e, norm_mul, norm_one_sub_ω, mul_one, Complex.norm_natCast]

/-- The three corners of `down q n` have distance `n` from each other. -/
theorem down_equilateral (q : ℂ) (n : ℕ) : dist q (q - n) = n ∧ dist q (q - n * ω) = n ∧
    dist (q - n) (q - n * ω) = n := by
  have e : q - n - (q - n * ω) = -(n * (1 - ω)) := by ring
  refine ⟨by simp, by simp [norm_ω], ?_⟩
  rw [dist_eq_norm, e, norm_neg, norm_mul, norm_one_sub_ω, mul_one, Complex.norm_natCast]

/-! ### Coordinates -/

/-- The second coordinate `v` of `u + v ω`. -/
noncomputable def cv (z : ℂ) : ℝ := z.im * (2 / √3)

/-- The first coordinate `u` of `u + v ω`. -/
noncomputable def cu (z : ℂ) : ℝ := z.re - cv z / 2

/-- The point with coordinates `u`, `v`. -/
noncomputable def pt (u v : ℝ) : ℂ := u + v * ω

theorem cv_pt (u v : ℝ) : cv (pt u v) = v := by
  have : √3 ≠ 0 := by positivity
  simp [cv, pt, ω]
  field_simp

theorem cu_pt (u v : ℝ) : cu (pt u v) = u := by
  rw [cu, cv_pt]
  simp [pt, ω]
  ring

theorem pt_coord (z : ℂ) : pt (cu z) (cv z) = z := by
  have : √3 ≠ 0 := by positivity
  apply Complex.ext
  · simp [pt, ω, cu]
    ring
  · simp [pt, ω, cv]
    field_simp

theorem isLinear_cv : IsLinearMap ℝ cv :=
  ⟨fun a b => by simp [cv]; ring, fun c a => by simp [cv]; ring⟩

theorem isLinear_cu : IsLinearMap ℝ cu :=
  ⟨fun a b => by simp [cu, cv]; ring, fun c a => by simp [cu, cv]; ring⟩

/-- A half-plane `a ≤ s u + t v`; its interior satisfies the strict inequality. -/
theorem lt_of_mem_interior {A : Set ℂ} {s t a : ℝ} (hst : 0 < s ^ 2 + t ^ 2)
    (h : ∀ z ∈ A, a ≤ s * cu z + t * cv z) {z : ℂ} (hz : z ∈ interior A) :
    a < s * cu z + t * cv z := by
  -- move a little against the direction `(s, t)`
  have cont : Continuous fun e : ℝ => pt (cu z - e * s) (cv z - e * t) := by
    unfold pt
    fun_prop
  have h₀ : pt (cu z - 0 * s) (cv z - 0 * t) = z := by simp [pt_coord]
  have near : ∀ᶠ e in nhds (0 : ℝ), pt (cu z - e * s) (cv z - e * t) ∈ A := by
    apply cont.continuousAt.eventually
    simp only [h₀]
    exact mem_interior_iff_mem_nhds.1 hz
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 near
  have := h _ (H (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith))
  rw [cu_pt, cv_pt] at this
  nlinarith [mul_pos (half_pos hε) hst]

/-! ### The triangles as halves of a square -/

theorem mem_convexHull_triple {a b c z : ℂ} {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : r + s + t = 1) (hz : r • a + s • b + t • c = z) : z ∈ convexHull ℝ {a, b, c} := by
  have key := (convex_convexHull ℝ {a, b, c}).sum_mem (t := Finset.univ) (w := ![r, s, t])
    (z := ![a, b, c]) (by intro i _; fin_cases i <;> simpa) (by simpa [Fin.sum_univ_three])
    (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
  simpa [Fin.sum_univ_three, ← hz] using key

theorem convex_le (a s t : ℝ) : Convex ℝ {z | a ≤ s * cu z + t * cv z} :=
  convex_halfSpace_ge (f := fun z => s * cu z + t * cv z)
    ⟨fun p q => by simp only [isLinear_cu.map_add, isLinear_cv.map_add]; ring,
      fun c p => by simp only [isLinear_cu.map_smul, isLinear_cv.map_smul, smul_eq_mul]; ring⟩ a

variable {x y : ℝ} {n : ℕ} {z : ℂ}

theorem mem_up (hn : 0 < n) : z ∈ up (pt x y) n ↔
    x ≤ cu z ∧ y ≤ cv z ∧ cu z + cv z ≤ x + y + n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e₁ : pt x y + n = pt (x + n) y := by simp only [pt]; push_cast; ring
  have e₂ : pt x y + n * ω = pt x (y + n) := by simp only [pt]; push_cast; ring
  rw [up, e₁, e₂]
  constructor
  · intro h
    have sub : ∀ a s t : ℝ, a ≤ s * x + t * y → a ≤ s * (x + n) + t * y →
        a ≤ s * x + t * (y + n) → a ≤ s * cu z + t * cv z := fun a s t h₁ h₂ h₃ =>
      convexHull_min (by rintro w (rfl | rfl | rfl) <;> simpa only [mem_ofPred_eq, cu_pt, cv_pt])
        (convex_le a s t) h
    have h₁ := sub x 1 0 (by linarith) (by linarith) (by linarith)
    have h₂ := sub y 0 1 (by linarith) (by linarith) (by linarith)
    have h₃ := sub (-(x + y + n)) (-1) (-1) (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine mem_convexHull_triple (r := (x + y + n - cu z - cv z) / n) (s := (cu z - x) / n)
      (t := (cv z - y) / n) (div_nonneg (by linarith) hn'.le) (div_nonneg (by linarith) hn'.le)
      (div_nonneg (by linarith) hn'.le) (by field_simp; ring) ?_
    conv_rhs => rw [← pt_coord z]
    simp only [pt, Complex.real_smul]
    push_cast
    field_simp
    ring

theorem mem_down (hn : 0 < n) : z ∈ down (pt (x + n) (y + n)) n ↔
    cu z ≤ x + n ∧ cv z ≤ y + n ∧ x + y + n ≤ cu z + cv z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e₁ : pt (x + n) (y + n) - n = pt x (y + n) := by simp only [pt]; push_cast; ring
  have e₂ : pt (x + n) (y + n) - n * ω = pt (x + n) y := by simp only [pt]; push_cast; ring
  rw [down, e₁, e₂]
  constructor
  · intro h
    have sub : ∀ a s t : ℝ, a ≤ s * (x + n) + t * (y + n) → a ≤ s * x + t * (y + n) →
        a ≤ s * (x + n) + t * y → a ≤ s * cu z + t * cv z := fun a s t h₁ h₂ h₃ =>
      convexHull_min (by rintro w (rfl | rfl | rfl) <;> simpa only [mem_ofPred_eq, cu_pt, cv_pt])
        (convex_le a s t) h
    have h₁ := sub (-(x + n)) (-1) 0 (by linarith) (by linarith) (by linarith)
    have h₂ := sub (-(y + n)) 0 (-1) (by linarith) (by linarith) (by linarith)
    have h₃ := sub (x + y + n) 1 1 (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine mem_convexHull_triple (r := (cu z + cv z - x - y - n) / n) (s := (x + n - cu z) / n)
      (t := (y + n - cv z) / n) (div_nonneg (by linarith) hn'.le) (div_nonneg (by linarith) hn'.le)
      (div_nonneg (by linarith) hn'.le) (by field_simp; ring) ?_
    conv_rhs => rw [← pt_coord z]
    simp only [pt, Complex.real_smul]
    push_cast
    field_simp
    ring

theorem mem_interior_up (hn : 0 < n) (h : z ∈ interior (up (pt x y) n)) :
    x < cu z ∧ y < cv z ∧ cu z + cv z < x + y + n := by
  have h₁ := lt_of_mem_interior (s := 1) (t := 0) (a := x) (by norm_num)
    (fun w hw => by linarith [((mem_up hn).1 hw).1]) h
  have h₂ := lt_of_mem_interior (s := 0) (t := 1) (a := y) (by norm_num)
    (fun w hw => by linarith [((mem_up hn).1 hw).2.1]) h
  have h₃ := lt_of_mem_interior (s := -1) (t := -1) (a := -(x + y + n)) (by norm_num)
    (fun w hw => by linarith [((mem_up hn).1 hw).2.2]) h
  exact ⟨by linarith, by linarith, by linarith⟩

theorem mem_interior_down (hn : 0 < n) (h : z ∈ interior (down (pt (x + n) (y + n)) n)) :
    cu z < x + n ∧ cv z < y + n ∧ x + y + n < cu z + cv z := by
  have h₁ := lt_of_mem_interior (s := -1) (t := 0) (a := -(x + n)) (by norm_num)
    (fun w hw => by linarith [((mem_down hn).1 hw).1]) h
  have h₂ := lt_of_mem_interior (s := 0) (t := -1) (a := -(y + n)) (by norm_num)
    (fun w hw => by linarith [((mem_down hn).1 hw).2.1]) h
  have h₃ := lt_of_mem_interior (s := 1) (t := 1) (a := x + y + n) (by norm_num)
    (fun w hw => by linarith [((mem_down hn).1 hw).2.2]) h
  exact ⟨by linarith, by linarith, by linarith⟩

end Triangles
