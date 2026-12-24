module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functions of two natural numbers with constant differences

`Top d τ f` says that the mixed differences of order `d` of `f : ℕ → ℕ → A` are constant, with the
values `τ 0, …, τ d`. Along a ray `t ↦ f (t a) (t b)` such a function has a constant difference of
order `d` (`Top.poly`), and a real sequence with a constant difference of order `d` that is not zero
is bounded on one side and unbounded on the other.
-/

@[expose] public section

namespace Repeats

section
variable {A : Type*} [AddCommGroup A]

/-- The difference in the first variable. -/
def dP (f : ℕ → ℕ → A) (p r : ℕ) : A := f (p + 1) r - f p r

/-- The difference in the second variable. -/
def dR (f : ℕ → ℕ → A) (p r : ℕ) : A := f p (r + 1) - f p r

/-- The mixed differences of order `d` of `f` are constant: `j` differences in the second variable
and `d - j` in the first one give `τ j`. -/
def Top : ℕ → (ℕ → A) → (ℕ → ℕ → A) → Prop
  | 0, τ, f => ∀ p r, f p r = τ 0
  | d + 1, τ, f => Top d τ (dP f) ∧ Top d (fun j => τ (j + 1)) (dR f)

/-- The difference of order `d` of the sequence `g` is the constant `c`. -/
def Poly : ℕ → A → (ℕ → A) → Prop
  | 0, c, g => ∀ t, g t = c
  | d + 1, c, g => Poly d c fun t => g (t + 1) - g t

/-- The values of the differences of order `d` of `(p, r) ↦ f (p + a) (r + b) - f p r` in terms of
the ones of order `d + 1` of `f`. -/
def step (a b : ℕ) (τ : ℕ → A) (j : ℕ) : A := a • τ j + b • τ (j + 1)

variable {d : ℕ} {τ τ' : ℕ → A} {f f' : ℕ → ℕ → A}

theorem Top.congr (h : Top d τ f) (hτ : ∀ j, τ j = τ' j) (hf : ∀ p r, f p r = f' p r) :
    Top d τ' f' := by
  obtain rfl : τ = τ' := funext hτ
  obtain rfl : f = f' := funext fun p => funext (hf p)
  exact h

theorem Top.zero (d : ℕ) : Top d (fun _ => (0 : A)) fun _ _ => 0 := by
  induction d with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    exact ⟨ih.congr (fun _ => rfl) fun p r => (sub_self _).symm,
      ih.congr (fun _ => rfl) fun p r => (sub_self _).symm⟩

theorem Top.add (h : Top d τ f) (h' : Top d τ' f') :
    Top d (fun j => τ j + τ' j) fun p r => f p r + f' p r := by
  induction d generalizing τ τ' f f' with
  | zero =>
    intro p r
    show f p r + f' p r = τ 0 + τ' 0
    rw [h p r, h' p r]
  | succ d ih =>
    exact ⟨(ih h.1 h'.1).congr (fun _ => rfl) fun p r => by simp only [dP]; abel,
      (ih h.2 h'.2).congr (fun _ => rfl) fun p r => by simp only [dR]; abel⟩

theorem Top.map {B : Type*} [AddCommGroup B] (φ : A →+ B) (h : Top d τ f) :
    Top d (fun j => φ (τ j)) fun p r => φ (f p r) := by
  induction d generalizing τ f with
  | zero =>
    intro p r
    show φ (f p r) = φ (τ 0)
    rw [h p r]
  | succ d ih =>
    exact ⟨(ih h.1).congr (fun _ => rfl) fun p r => by simp only [dP, map_sub],
      (ih h.2).congr (fun _ => rfl) fun p r => by simp only [dR, map_sub]⟩

theorem Top.shift (a b : ℕ) (h : Top d τ f) : Top d τ fun p r => f (p + a) (r + b) := by
  induction d generalizing τ f with
  | zero => exact fun _ _ => h _ _
  | succ d ih =>
    exact ⟨(ih h.1).congr (fun _ => rfl) fun p r => by simp only [dP, Nat.add_right_comm p a 1],
      (ih h.2).congr (fun _ => rfl) fun p r => by simp only [dR, Nat.add_right_comm r b 1]⟩

/-- The difference along `(a, b)` lowers the order by one. -/
theorem Top.sub_shift (h : Top (d + 1) τ f) (a b : ℕ) :
    Top d (step a b τ) fun p r => f (p + a) (r + b) - f p r := by
  have first : ∀ a : ℕ, Top d (step a 0 τ) fun p r => f (p + a) (r + 0) - f p r := by
    intro a
    induction a with
    | zero =>
      exact (Top.zero d).congr (fun j => by simp [step]) fun p r => by simp
    | succ a ih =>
      refine (ih.add (h.1.shift a 0)).congr (fun j => ?_) fun p r => ?_
      · simp only [step, succ_nsmul, zero_nsmul]
        abel
      · simp only [dP, ← add_assoc]
        abel
  induction b with
  | zero => exact first a
  | succ b ih =>
    refine (ih.add (h.2.shift a b)).congr (fun j => ?_) fun p r => ?_
    · simp only [step, succ_nsmul]
      abel
    · simp only [dR, ← add_assoc]
      abel

/-- A function with constant differences of order one. -/
theorem Top.eq_one (h : Top 1 τ f) (p r : ℕ) : f p r = f 0 0 + p • τ 0 + r • τ 1 := by
  have hP : ∀ p r, dP f p r = τ 0 := h.1
  have hR : ∀ p r, dR f p r = τ 1 := h.2
  have row : ∀ p, f p 0 = f 0 0 + p • τ 0 := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      calc f (p + 1) 0 = f p 0 + dP f p 0 := by simp [dP]
        _ = f 0 0 + (p + 1) • τ 0 := by rw [ih, hP, succ_nsmul]; abel
  induction r with
  | zero => simp [row p]
  | succ r ih =>
    calc f p (r + 1) = f p r + dR f p r := by simp [dR]
      _ = f 0 0 + p • τ 0 + (r + 1) • τ 1 := by rw [ih, hR, succ_nsmul]; abel

theorem Poly.congr {c : A} {g g' : ℕ → A} (h : Poly d c g) (hg : ∀ t, g t = g' t) :
    Poly d c g' := by
  obtain rfl : g = g' := funext hg
  exact h

theorem Poly.neg {c : A} {g : ℕ → A} (h : Poly d c g) : Poly d (-c) fun t => -g t := by
  induction d generalizing g with
  | zero =>
    intro t
    show -g t = -c
    rw [h t]
  | succ d ih =>
    refine (ih (g := fun t => g (t + 1) - g t) h).congr fun t => ?_
    show -(g (t + 1) - g t) = -g (t + 1) - -g t
    abel

theorem Poly.map {B : Type*} [AddCommGroup B] (φ : A →+ B) {c : A} {g : ℕ → A}
    (h : Poly d c g) : Poly d (φ c) fun t => φ (g t) := by
  induction d generalizing g with
  | zero =>
    intro t
    show φ (g t) = φ c
    rw [h t]
  | succ d ih =>
    refine (ih (g := fun t => g (t + 1) - g t) h).congr fun t => ?_
    show φ (g (t + 1) - g t) = φ (g (t + 1)) - φ (g t)
    exact map_sub φ _ _

/-- Along a ray the difference of order `d` is constant. -/
theorem Top.poly (a b : ℕ) (h : Top d τ f) :
    Poly d (((step a b)^[d] τ) 0) fun t => f (t * a) (t * b) := by
  induction d generalizing τ f with
  | zero => exact fun _ => h _ _
  | succ d ih =>
    refine (ih (h.sub_shift a b)).congr fun t => ?_
    show _ = f ((t + 1) * a) ((t + 1) * b) - f (t * a) (t * b)
    rw [Nat.add_one_mul, Nat.add_one_mul]

end

/-- The differences of order `d` along a ray, if the ones of `f` are a geometric sequence. -/
theorem iterate_step_geom {R : Type*} [CommRing R] (a b : ℕ) (w : R) (d : ℕ) : ∀ κ : R,
    (step a b)^[d] (fun j => κ * w ^ j) = fun j => κ * (a + b * w) ^ d * w ^ j := by
  induction d with
  | zero => intro κ; simp
  | succ d ih =>
    intro κ
    have e : step a b (fun j => κ * w ^ j) = fun j => (a + b * w) * κ * w ^ j := by
      funext j
      simp only [step, nsmul_eq_mul]
      ring
    rw [Function.iterate_succ_apply, e, ih]
    funext j
    ring

/-- An integer function with constant differences of order two. -/
theorem Top.two_mul_eq {τ : ℕ → ℤ} {f : ℕ → ℕ → ℤ} (h : Top 2 τ f) (p r : ℕ) :
    2 * f p r = 2 * f 0 0 + (2 * dP f 0 0 - τ 0) * p + (2 * dR f 0 0 - τ 2) * r + τ 0 * p ^ 2 +
      2 * τ 1 * (p * r) + τ 2 * r ^ 2 := by
  have hP := Top.eq_one h.1
  have hR := Top.eq_one h.2
  simp only [nsmul_eq_mul, Nat.reduceAdd] at hP hR
  have row : ∀ p : ℕ,
      2 * f p 0 = 2 * f 0 0 + (2 * dP f 0 0 - τ 0) * p + τ 0 * p ^ 2 := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      have e : f (p + 1) 0 = f p 0 + dP f p 0 := by simp [dP]
      have := hP p 0
      push_cast at this ⊢
      linarith
  induction r with
  | zero => simpa using row p
  | succ r ih =>
    have e : f p (r + 1) = f p r + dR f p r := by simp [dR]
    have := hR p r
    push_cast at this ⊢
    linarith

/-! ### Real sequences -/

/-- A sequence whose differences are at least `ε > 0` from some point on is unbounded. -/
theorem exists_forall_le_of_sub {g : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) {t₀ : ℕ}
    (h : ∀ t, t₀ ≤ t → ε ≤ g (t + 1) - g t) (K : ℝ) : ∃ t₁, ∀ t, t₁ ≤ t → K ≤ g t := by
  have lin : ∀ n : ℕ, g t₀ + n * ε ≤ g (t₀ + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (t₀ + n) (Nat.le_add_right _ _)
      rw [← add_assoc]
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((K - g t₀) / ε)
  refine ⟨t₀ + n, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h₁ := lin (n + k)
  have h₂ : K - g t₀ ≤ n * ε := (div_le_iff₀ hε).1 hn
  have h₃ : (0 : ℝ) ≤ k * ε := by positivity
  rw [← add_assoc] at h₁
  push_cast at h₁
  linarith

/-- A sequence with a constant positive difference of order `d + 1` is unbounded. -/
theorem Poly.exists_forall_le {d : ℕ} {c : ℝ} {g : ℕ → ℝ} (h : Poly (d + 1) c g) (hc : 0 < c)
    (K : ℝ) : ∃ t₁, ∀ t, t₁ ≤ t → K ≤ g t := by
  induction d generalizing g K with
  | zero => exact exists_forall_le_of_sub hc (t₀ := 0) (fun t _ => (h t).ge) K
  | succ d ih =>
    obtain ⟨t₀, ht₀⟩ := ih (g := fun t => g (t + 1) - g t) h 1
    exact exists_forall_le_of_sub one_pos ht₀ K

/-- A sequence with a constant negative difference of order `d` is bounded above. -/
theorem Poly.exists_le {d : ℕ} {c : ℝ} {g : ℕ → ℝ} (h : Poly d c g) (hc : c < 0) :
    ∃ K, ∀ t, g t ≤ K := by
  cases d with
  | zero => exact ⟨c, fun t => (h t).le⟩
  | succ d =>
    obtain ⟨t₁, ht₁⟩ := h.neg.exists_forall_le (neg_pos.2 hc) 0
    obtain ⟨K, hK⟩ := Finset.exists_le ((Finset.range t₁).image g)
    refine ⟨max K 0, fun t => ?_⟩
    by_cases ht : t < t₁
    · exact (hK _ (Finset.mem_image_of_mem g (Finset.mem_range.2 ht))).trans (le_max_left _ _)
    · have := ht₁ t (by omega)
      exact le_max_of_le_right (by linarith)

end Repeats
