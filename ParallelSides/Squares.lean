module

public import ParallelSides.Tilings
public import ConnectedSquares.Main
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# In a tiling by squares of sides `1, 2, 3, …` all squares are parallel

The squares may be turned by any angles. `Tiles.parallel` says that in a tiling of the plane the
angles differ by multiples of a quarter turn, and `Tiles.exists_isTiling` moves the tiling to one
with sides parallel to the axes.
-/

@[expose] public noncomputable section

namespace TiltedSquares

open Set PlaneTilings Real

/-- The closed square of side `n` with one corner at `(x n, y n)`, turned about this corner by the
angle `θ n`. -/
def square (x y θ : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ s ∈ Icc (0 : ℝ) n, ∃ t ∈ Icc (0 : ℝ) n,
    p = (x n + s * cos (θ n) - t * sin (θ n), y n + s * sin (θ n) + t * cos (θ n))}

/-- One square of each side `n ∈ S` tile the plane: the closed squares cover it, and their
interiors are disjoint. -/
def Tiles (S : Set ℕ) (x y θ : ℕ → ℝ) : Prop :=
  (∀ n ∈ S, 0 < n) ∧ ⋃ n ∈ S, square x y θ n = univ ∧
    ∀ m ∈ S, ∀ n ∈ S, m ≠ n → Disjoint (interior (square x y θ m)) (interior (square x y θ n))

variable {S : Set ℕ} {x y θ : ℕ → ℝ}

/-- The coordinate in the direction of the angle `α`. -/
def coord (α : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  cos α • ContinuousLinearMap.fst ℝ ℝ ℝ + sin α • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem coord_apply (α : ℝ) (p : ℝ × ℝ) : coord α p = cos α * p.1 + sin α * p.2 := by
  simp [coord]

theorem coord_ne_zero (α : ℝ) : coord α ≠ 0 := fun h ↦ by
  have : coord α (cos α, sin α) = 0 := by rw [h]; rfl
  rw [coord_apply] at this
  nlinarith [sin_sq_add_cos_sq α]

/-- The inner normals of the four sides of a square. -/
def normal (θ : ℕ → ℝ) (n : ℕ) (k : Fin 4) : ℝ × ℝ →L[ℝ] ℝ := coord (θ n + k * (π / 2))

/-- The four sides lie on the lines `normal θ n k p = bound x y θ n k`. -/
def bound (x y θ : ℕ → ℝ) (n : ℕ) (k : Fin 4) : ℝ :=
  normal θ n k (x n, y n) - if k = 0 ∨ k = 1 then 0 else n

theorem normal_apply (θ : ℕ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    normal θ n 0 p = cos (θ n) * p.1 + sin (θ n) * p.2 ∧
    normal θ n 1 p = -sin (θ n) * p.1 + cos (θ n) * p.2 ∧
    normal θ n 2 p = -(cos (θ n) * p.1 + sin (θ n) * p.2) ∧
    normal θ n 3 p = -(-sin (θ n) * p.1 + cos (θ n) * p.2) := by
  have h₂ : θ n + 2 * (π / 2) = θ n + π := by ring
  have h₃ : θ n + 3 * (π / 2) = θ n + π / 2 + π := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [normal, coord_apply, h₂, h₃, cos_add_pi_div_two, sin_add_pi_div_two, cos_add_pi,
      sin_add_pi] <;> ring

/-- The coordinates of a point with respect to the square of side `n`. -/
theorem coordinates (x y θ : ℕ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ∃ s t : ℝ,
    p = (x n + s * cos (θ n) - t * sin (θ n), y n + s * sin (θ n) + t * cos (θ n)) ∧
    normal θ n 0 p = bound x y θ n 0 + s ∧ normal θ n 1 p = bound x y θ n 1 + t ∧
    normal θ n 2 p = bound x y θ n 2 + (n - s) ∧ normal θ n 3 p = bound x y θ n 3 + (n - t) := by
  have h := sin_sq_add_cos_sq (θ n)
  refine ⟨cos (θ n) * (p.1 - x n) + sin (θ n) * (p.2 - y n),
    -sin (θ n) * (p.1 - x n) + cos (θ n) * (p.2 - y n), Prod.ext ?_ ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (x n - p.1) * h
  · linear_combination (y n - p.2) * h
  all_goals
    simp only [bound, normal_apply, Fin.isValue, true_or, or_true, ite_true, Fin.reduceEq, or_self,
      ite_false]
    ring

theorem square_eq (x y θ : ℕ → ℝ) (n : ℕ) :
    square x y θ n = polygon (normal θ n) (bound x y θ n) := by
  ext p
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩ k
    have h := sin_sq_add_cos_sq (θ n)
    have e₀ : normal θ n 0 (x n + s * cos (θ n) - t * sin (θ n),
        y n + s * sin (θ n) + t * cos (θ n)) = normal θ n 0 (x n, y n) + s := by
      simp only [normal_apply]; linear_combination s * h
    have e₁ : normal θ n 1 (x n + s * cos (θ n) - t * sin (θ n),
        y n + s * sin (θ n) + t * cos (θ n)) = normal θ n 1 (x n, y n) + t := by
      simp only [normal_apply]; linear_combination t * h
    have e₂ : ∀ p, normal θ n 2 p = -normal θ n 0 p := fun p ↦ by simp only [normal_apply]
    have e₃ : ∀ p, normal θ n 3 p = -normal θ n 1 p := fun p ↦ by simp only [normal_apply]
    fin_cases k <;> simp [bound, e₂, e₃, e₀, e₁] <;> linarith [hs.1, hs.2, ht.1, ht.2]
  · intro hp
    obtain ⟨s, t, e, h₀, h₁, h₂, h₃⟩ := coordinates x y θ n p
    exact ⟨s, ⟨by linarith [hp 0], by linarith [hp 2]⟩, t, ⟨by linarith [hp 1], by linarith [hp 3]⟩,
      e⟩

/-- A square has only four corners. -/
theorem countable_corners (x y θ : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (corners (normal θ n) (bound x y θ n)).Countable := by
  let c : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (x n + q.1 * cos (θ n) - q.2 * sin (θ n), y n + q.1 * sin (θ n) + q.2 * cos (θ n))
  have hfin : (({0, (n : ℝ)} : Set ℝ) ×ˢ ({0, (n : ℝ)} : Set ℝ)).Finite :=
    (toFinite _).prod (toFinite _)
  refine (hfin.image c).countable.mono ?_
  rintro p ⟨-, k, l, hkl, hk, hl⟩
  obtain ⟨s, t, e, h₀, h₁, h₂, h₃⟩ := coordinates x y θ n p
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have side : ∀ k : Fin 4, normal θ n k p = bound x y θ n k →
      (k = 0 ∧ s = 0) ∨ (k = 1 ∧ t = 0) ∨ (k = 2 ∧ s = n) ∨ (k = 3 ∧ t = n) := by
    intro k hk
    match k, hk with
    | 0, hk => exact .inl ⟨rfl, by linarith⟩
    | 1, hk => exact .inr (.inl ⟨rfl, by linarith⟩)
    | 2, hk => exact .inr (.inr (.inl ⟨rfl, by linarith⟩))
    | 3, hk => exact .inr (.inr (.inr ⟨rfl, by linarith⟩))
  refine ⟨(s, t), ?_, e.symm⟩
  simp only [mem_prod, mem_insert_iff, mem_singleton_iff]
  rcases side k hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    rcases side l hl with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
    first
    | exact absurd rfl hkl
    | exact absurd (h.symm.trans h') hn'.ne
    | exact absurd (h'.symm.trans h) hn'.ne
    | exact ⟨by tauto, by tauto⟩

/-- The centre of the square. -/
def centre (x y θ : ℕ → ℝ) (n : ℕ) : ℝ × ℝ :=
  (x n + n / 2 * cos (θ n) - n / 2 * sin (θ n), y n + n / 2 * sin (θ n) + n / 2 * cos (θ n))

theorem ball_subset_square (x y θ : ℕ → ℝ) (n : ℕ) :
    Metric.ball (centre x y θ n) (n / 4) ⊆ square x y θ n := by
  intro p hp
  have h := sin_sq_add_cos_sq (θ n)
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hp
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp
  have hc := abs_le.1 (abs_cos_le_one (θ n))
  have hs := abs_le.1 (abs_sin_le_one (θ n))
  obtain ⟨u, hu⟩ : ∃ u, u = p.1 - (centre x y θ n).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = p.2 - (centre x y θ n).2 := ⟨_, rfl⟩
  rw [← hu] at h₁ h₂
  rw [← hv] at h₃ h₄
  have b₁ : |cos (θ n) * u| ≤ n / 4 := by
    rw [abs_mul]
    nlinarith [abs_cos_le_one (θ n), abs_nonneg u, abs_nonneg (cos (θ n)), abs_lt.2 ⟨h₁, h₂⟩]
  have b₂ : |sin (θ n) * v| ≤ n / 4 := by
    rw [abs_mul]
    nlinarith [abs_sin_le_one (θ n), abs_nonneg v, abs_nonneg (sin (θ n)), abs_lt.2 ⟨h₃, h₄⟩]
  have b₃ : |sin (θ n) * u| ≤ n / 4 := by
    rw [abs_mul]
    nlinarith [abs_sin_le_one (θ n), abs_nonneg u, abs_nonneg (sin (θ n)), abs_lt.2 ⟨h₁, h₂⟩]
  have b₄ : |cos (θ n) * v| ≤ n / 4 := by
    rw [abs_mul]
    nlinarith [abs_cos_le_one (θ n), abs_nonneg v, abs_nonneg (cos (θ n)), abs_lt.2 ⟨h₃, h₄⟩]
  rw [abs_le] at b₁ b₂ b₃ b₄
  refine ⟨n / 2 + (cos (θ n) * u + sin (θ n) * v), ⟨by linarith, by linarith⟩,
    n / 2 + (cos (θ n) * v - sin (θ n) * u), ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
  · simp only [centre] at hu ⊢
    linear_combination (-u) * h - hu
  · simp only [centre] at hv ⊢
    linear_combination (-v) * h - hv

theorem square_subset_ball (x y θ : ℕ → ℝ) (n : ℕ) :
    square x y θ n ⊆ Metric.closedBall (centre x y θ n) (4 * (n / 4)) := by
  rintro p ⟨s, hs, t, ht, rfl⟩
  have hs' : |s - n / 2| ≤ n / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht' : |t - n / 2| ≤ n / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have key : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |(s - n / 2) * a + (t - n / 2) * b| ≤ 4 * ((n : ℝ) / 4) := by
    intro a b ha hb
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (s - n / 2), abs_nonneg (t - n / 2), abs_nonneg a, abs_nonneg b]
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · convert key (cos (θ n)) (-sin (θ n)) (abs_cos_le_one _) (by simpa using abs_sin_le_one _) using 2
    simp only [centre]
    ring
  · convert key (sin (θ n)) (cos (θ n)) (abs_sin_le_one _) (abs_cos_le_one _) using 2
    simp only [centre]
    ring

/-- The angles differ by a multiple of a quarter turn. -/
theorem Tiles.parallel (h : Tiles S x y θ) {m n : ℕ} (hm : m ∈ S) (hn : n ∈ S) :
    sin (2 * (θ m - θ n)) = 0 := by
  obtain ⟨pos, cover, disj⟩ := h
  let F : S → Set (ℝ × ℝ) := fun n ↦ square x y θ n
  have hF : ∀ n : S, F n = polygon (normal θ n) (bound x y θ n) := fun n ↦ square_eq x y θ n
  have disj' : Pairwise fun i j : S ↦ Disjoint (interior (F i)) (interior (F j)) :=
    fun i j hij ↦ disj i i.2 j j.2 fun e ↦ hij (Subtype.ext e)
  have pos' : ∀ n : S, (1 : ℝ) ≤ (n : ℕ) := fun n ↦ by exact_mod_cast pos n n.2
  have inner : ∀ n : S, Metric.ball (centre x y θ n) ((n : ℕ) / 4) ⊆ F n :=
    fun n ↦ ball_subset_square x y θ n
  have finite : LocallyFinite F :=
    locallyFinite_of_fat (ρ := 1 / 4) (C := 4) (by norm_num)
      (r := fun n ↦ (n : ℕ) / 4) (fun n ↦ by linarith [pos' n])
      (fun n ↦ hF n ▸ convex_polygon) inner (fun n ↦ square_subset_ball x y θ n) disj'
  refine related_of_cover (F := F) (r := fun i j ↦ sin (2 * (θ i - θ j)) = 0)
    (V := ⋃ n : S, corners (normal θ n) (bound x y θ n))
    (by rw [rank_prod', Module.rank_self, one_add_one_eq_two]; exact Cardinal.one_lt_two) (fun n ↦ hF n ▸ isClosed_polygon) finite
    (by rw [← cover, biUnion_eq_iUnion])
    (fun n ↦ ⟨centre x y θ n, interior_maximal (inner n) Metric.isOpen_ball
      (Metric.mem_ball_self (by linarith [pos' n]))⟩)
    (countable_iUnion fun n ↦ countable_corners x y θ (pos n n.2)) (fun i ↦ by simp)
    (fun i j k hij hjk ↦ ?_) (fun i j p hi hj hp ↦ ?_) ⟨m, hm⟩ ⟨n, hn⟩
  · rw [show 2 * (θ i - θ k) = 2 * (θ i - θ j) + 2 * (θ j - θ k) by ring, sin_add, hij, hjk]
    simp
  · by_cases hij : i = j
    · simp [hij]
    rw [mem_iUnion, not_exists] at hp
    rw [hF] at hi hj
    obtain ⟨k, l, c, -, e⟩ := exists_opposite (fun _ ↦ coord_ne_zero _) (fun _ ↦ coord_ne_zero _)
      (hF i ▸ hF j ▸ disj' hij) hi hj (hp i) (hp j)
    have e' : ∀ p, coord (θ j + l * (π / 2)) p = -(c * coord (θ i + k * (π / 2)) p) := fun p ↦ by
      rw [e]
      rfl
    have e₁ := e' (1, 0)
    have e₂ := e' (0, 1)
    simp only [coord_apply, mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
    have hsin : sin (θ i + k * (π / 2) - (θ j + l * (π / 2))) = 0 := by
      rw [sin_sub, e₁, e₂]
      ring
    obtain ⟨z, hz⟩ := sin_eq_zero_iff.1 hsin
    refine sin_eq_zero_iff.2 ⟨2 * z - k + l, ?_⟩
    push_cast
    linear_combination 2 * hz

/-- The reflection that maps the direction of the angle `α` to the first axis. -/
def reflection (α : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let r := (coord α).prod (-coord (α + π / 2))
  have h : r ∘L r = .id ℝ (ℝ × ℝ) := ContinuousLinearMap.ext fun p ↦ by
    have h := sin_sq_add_cos_sq α
    refine Prod.ext ?_ ?_ <;>
      simp [r, coord_apply, cos_add_pi_div_two, sin_add_pi_div_two]
    · linear_combination p.1 * h
    · linear_combination p.2 * h
  .ofContinuousLinearMap r r h h

theorem reflection_apply (α : ℝ) (p : ℝ × ℝ) :
    reflection α p = (cos α * p.1 + sin α * p.2, sin α * p.1 - cos α * p.2) := by
  refine Prod.ext ?_ ?_ <;>
    simp [reflection, coord_apply, cos_add_pi_div_two, sin_add_pi_div_two]
  ring

/-- A square parallel to the direction `α` becomes parallel to the axes. -/
theorem exists_image_eq {α : ℝ} {n : ℕ} (h : sin (2 * (θ n - α)) = 0) :
    ∃ q : ℝ × ℝ, reflection α '' square x y θ n = Icc q.1 (q.1 + n) ×ˢ Icc q.2 (q.2 + n) := by
  obtain ⟨X, hX⟩ : ∃ X, X = cos α * x n + sin α * y n := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = sin α * x n - cos α * y n := ⟨_, rfl⟩
  have image : ∀ p, p ∈ reflection α '' square x y θ n ↔
      ∃ s ∈ Icc (0 : ℝ) n, ∃ t ∈ Icc (0 : ℝ) n,
        p = (X + s * cos (θ n - α) - t * sin (θ n - α),
          Y - s * sin (θ n - α) - t * cos (θ n - α)) := by
    intro p
    have e : ∀ s t : ℝ, reflection α (x n + s * cos (θ n) - t * sin (θ n),
        y n + s * sin (θ n) + t * cos (θ n)) = (X + s * cos (θ n - α) - t * sin (θ n - α),
          Y - s * sin (θ n - α) - t * cos (θ n - α)) := by
      intro s t
      rw [reflection_apply, cos_sub, sin_sub, hX, hY]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
    constructor
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
      exact ⟨s, hs, t, ht, e s t⟩
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨_, ⟨s, hs, t, ht, rfl⟩, e s t⟩
  rw [sin_two_mul] at h
  have hsq := sin_sq_add_cos_sq (θ n - α)
  generalize sin (θ n - α) = b at *
  generalize cos (θ n - α) = a at *
  have cases : (b = 0 ∧ (a = 1 ∨ a = -1)) ∨ (a = 0 ∧ (b = 1 ∨ b = -1)) := by
    rcases mul_eq_zero.1 h with h | rfl
    · obtain rfl : b = 0 := by linarith
      exact .inl ⟨rfl, sq_eq_one_iff.1 (by linarith)⟩
    · exact .inr ⟨rfl, sq_eq_one_iff.1 (by linarith)⟩
  have mem : ∀ q p : ℝ × ℝ, p ∈ Icc q.1 (q.1 + n) ×ˢ Icc q.2 (q.2 + n) ↔
      (q.1 ≤ p.1 ∧ p.1 ≤ q.1 + n) ∧ q.2 ≤ p.2 ∧ p.2 ≤ q.2 + n := fun q p ↦ Iff.rfl
  rcases cases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · refine ⟨(X, Y - n), Set.ext fun p ↦ (image p).trans ?_⟩
    rw [mem]
    constructor
    · rintro ⟨s, ⟨h₁, h₂⟩, t, ⟨h₃, h₄⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      simp only at h₁ h₂ h₃ h₄
      exact ⟨p.1 - X, ⟨by linarith, by linarith⟩, Y - p.2, ⟨by linarith, by linarith⟩,
        Prod.ext (by simp) (by simp)⟩
  · refine ⟨(X - n, Y), Set.ext fun p ↦ (image p).trans ?_⟩
    rw [mem]
    constructor
    · rintro ⟨s, ⟨h₁, h₂⟩, t, ⟨h₃, h₄⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      simp only at h₁ h₂ h₃ h₄
      exact ⟨X - p.1, ⟨by linarith, by linarith⟩, p.2 - Y, ⟨by linarith, by linarith⟩,
        Prod.ext (by simp) (by simp)⟩
  · refine ⟨(X - n, Y - n), Set.ext fun p ↦ (image p).trans ?_⟩
    rw [mem]
    constructor
    · rintro ⟨s, ⟨h₁, h₂⟩, t, ⟨h₃, h₄⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      simp only at h₁ h₂ h₃ h₄
      exact ⟨Y - p.2, ⟨by linarith, by linarith⟩, X - p.1, ⟨by linarith, by linarith⟩,
        Prod.ext (by simp) (by simp)⟩
  · refine ⟨(X, Y), Set.ext fun p ↦ (image p).trans ?_⟩
    rw [mem]
    constructor
    · rintro ⟨s, ⟨h₁, h₂⟩, t, ⟨h₃, h₄⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      simp only at h₁ h₂ h₃ h₄
      exact ⟨p.2 - Y, ⟨by linarith, by linarith⟩, p.1 - X, ⟨by linarith, by linarith⟩,
        Prod.ext (by simp) (by simp)⟩

/-- After a reflection the sides are parallel to the axes. -/
theorem Tiles.exists_isTiling (h : Tiles S x y θ) (hS : S.Nonempty) :
    ∃ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (x' y' : ℕ → ℝ), ConnectedSquares.IsTiling S x' y' ∧
      ∀ n ∈ S, e '' square x y θ n = ConnectedSquares.square x' y' n := by
  obtain ⟨m, hm⟩ := hS
  have key : ∀ n, ∃ q : ℝ × ℝ, n ∈ S →
      reflection (θ m) '' square x y θ n = Icc q.1 (q.1 + n) ×ˢ Icc q.2 (q.2 + n) := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨q, hq⟩ := exists_image_eq (x := x) (y := y) (h.parallel hn hm)
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose q hq using key
  refine ⟨reflection (θ m), fun n ↦ (q n).1, fun n ↦ (q n).2, ⟨h.1, ?_, ?_⟩, hq⟩
  · change ⋃ n ∈ S, Icc (q n).1 ((q n).1 + n) ×ˢ Icc (q n).2 ((q n).2 + n) = univ
    rw [← iUnion₂_congr hq, ← image_iUnion₂, h.2.1, image_univ]
    exact (reflection (θ m)).surjective.range_eq
  · intro i hi j hj hij
    have key : ∀ n ∈ S, interior (ConnectedSquares.square (fun n ↦ (q n).1) (fun n ↦ (q n).2) n) =
        reflection (θ m) '' interior (square x y θ n) := fun n hn ↦ by
      rw [← ContinuousLinearEquiv.coe_toHomeomorph, Homeomorph.image_interior]
      exact congrArg interior (hq n hn).symm
    change Disjoint (interior _) (interior _)
    rw [key i hi, key j hj]
    exact (disjoint_image_iff (reflection (θ m)).injective).2 (h.2.2 i hi j hj hij)

end TiltedSquares
