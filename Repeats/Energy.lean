module

public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An energy estimate

Let `u` be a function on `ℤ × ℤ` with integer values that is harmonic for the walk with the steps
`(-1, -1)`, `(2, -1)`, `(-1, 2)`. The sum of the squares of its differences over a square is at most
three times the sum of `u ^ 2` over a frame around the square (`energy_le`). Averaging over `L`
frames and repeating this `k` times bounds the `k`-th difference by `(3 / L) ^ k` times the sum of
`u ^ 2` over a square of radius `2 L k`. As the values are integers, the `k`-th difference vanishes
where `u` is small compared with `L ^ (k / 2)` (`iterate_D_eq_zero`). If the sum of three neighbours
is zero, the differences are the sums of three neighbours in a row (`iterate_D_eq`). A function
with this relation whose sums of three neighbours in a row vanish depends only on `x + 2 y` modulo
three (`add_three_of_S_eq_zero`, `up_of_S_eq_zero`).
-/

@[expose] public section

namespace Repeats

/-- The sum of three neighbours is zero. -/
def Rel (u : ℤ → ℤ → ℤ) (x y : ℤ) : Prop := u x y + u (x + 1) y + u x (y + 1) = 0

/-- `u` is harmonic at `(x, y)` for the walk with the steps `(-1, -1)`, `(2, -1)`, `(-1, 2)`. -/
def Harm (u : ℤ → ℤ → ℤ) (x y : ℤ) : Prop :=
  3 * u x y = u (x - 1) (y - 1) + u (x + 2) (y - 1) + u (x - 1) (y + 2)

/-- The difference in the direction `(-1, -1)`. -/
def D (u : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ := u (x - 1) (y - 1) - u x y

/-- The square of radius `n` around `(x₀, y₀)`. -/
def box (x₀ y₀ : ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (x₀ - n) (x₀ + n) ×ˢ Finset.Icc (y₀ - n) (y₀ + n)

/-- The sum of `u ^ 2` over a square. -/
def W (u : ℤ → ℤ → ℤ) (x₀ y₀ : ℤ) (n : ℕ) : ℤ := ∑ q ∈ box x₀ y₀ n, u q.1 q.2 ^ 2

variable {u : ℤ → ℤ → ℤ} {x₀ y₀ x y : ℤ} {n m : ℕ}

/-- The relation between three neighbours makes the function harmonic. -/
theorem harm_of_rel (h : ∀ a b : ℤ, x - 1 ≤ a → a ≤ x + 1 → y - 1 ≤ b → b ≤ y + 1 → Rel u a b) :
    Harm u x y := by
  have h₀ := h x y (by omega) (by omega) (by omega) (by omega)
  have h₁ := h (x - 1) (y - 1) (by omega) (by omega) (by omega) (by omega)
  have h₂ := h x (y - 1) (by omega) (by omega) (by omega) (by omega)
  have h₃ := h (x + 1) (y - 1) (by omega) (by omega) (by omega) (by omega)
  have h₄ := h (x - 1) y (by omega) (by omega) (by omega) (by omega)
  have h₅ := h (x - 1) (y + 1) (by omega) (by omega) (by omega) (by omega)
  unfold Rel at h₀ h₁ h₂ h₃ h₄ h₅
  rw [sub_add_cancel, sub_add_cancel] at h₁
  rw [sub_add_cancel] at h₂ h₄
  rw [show x + 1 + 1 = x + 2 by ring, sub_add_cancel] at h₃
  rw [sub_add_cancel, show y + 1 + 1 = y + 2 by ring] at h₅
  unfold Harm
  linarith

theorem Harm.D (h : Harm u x y) (h' : Harm u (x - 1) (y - 1)) : Harm (D u) x y := by
  unfold Harm Repeats.D at *
  rw [show x + 2 - 1 = x - 1 + 2 by ring, show y + 2 - 1 = y - 1 + 2 by ring]
  linarith

theorem box_subset (h : n ≤ m) : box x₀ y₀ n ⊆ box x₀ y₀ m := by
  intro q hq
  simp only [box, Finset.mem_product, Finset.mem_Icc] at hq ⊢
  omega

theorem card_box (x₀ y₀ : ℤ) (n : ℕ) : (box x₀ y₀ n).card = (2 * n + 1) ^ 2 := by
  have : ∀ c : ℤ, (c + n + 1 - (c - n)).toNat = 2 * n + 1 := fun c => by omega
  rw [box, Finset.card_product, Int.card_Icc, Int.card_Icc, this, this, sq]

theorem W_nonneg (u : ℤ → ℤ → ℤ) (x₀ y₀ : ℤ) (n : ℕ) : 0 ≤ W u x₀ y₀ n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem W_mono (u : ℤ → ℤ → ℤ) (x₀ y₀ : ℤ) (h : n ≤ m) : W u x₀ y₀ n ≤ W u x₀ y₀ m :=
  Finset.sum_le_sum_of_subset_of_nonneg (box_subset h) fun _ _ _ => sq_nonneg _

theorem W_le {H : ℕ} (bound : ∀ q ∈ box x₀ y₀ n, |u q.1 q.2| ≤ H) :
    W u x₀ y₀ n ≤ (2 * (n : ℤ) + 1) ^ 2 * (H : ℤ) ^ 2 :=
  calc W u x₀ y₀ n ≤ ∑ _q ∈ box x₀ y₀ n, (H : ℤ) ^ 2 := Finset.sum_le_sum fun q hq =>
        sq_le_sq' (neg_le_of_abs_le (bound q hq)) (le_of_abs_le (bound q hq))
    _ = (2 * (n : ℤ) + 1) ^ 2 * (H : ℤ) ^ 2 := by
      rw [Finset.sum_const, card_box, nsmul_eq_mul]
      push_cast
      ring

/-- A sum over a shifted square is at most the sum over a larger square. -/
theorem sum_shift_le (f : ℤ → ℤ → ℤ) (hf : ∀ x y, 0 ≤ f x y) {a b : ℤ} (ha : |a| ≤ 2)
    (hb : |b| ≤ 2) (x₀ y₀ : ℤ) (n : ℕ) :
    ∑ q ∈ box x₀ y₀ n, f (q.1 + a) (q.2 + b) ≤ ∑ q ∈ box x₀ y₀ (n + 2), f q.1 q.2 := by
  have e : ∑ q ∈ (box x₀ y₀ n).image (fun q : ℤ × ℤ => (q.1 + a, q.2 + b)), f q.1 q.2 =
      ∑ q ∈ box x₀ y₀ n, f (q.1 + a) (q.2 + b) :=
    Finset.sum_image fun p _ q _ h => by
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2
  rw [← e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => hf _ _
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
  rw [abs_le] at ha hb
  simp only [box, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  omega

/-- **The energy of a harmonic function** in a square is bounded by its values around the square. -/
theorem energy_le (h : ∀ q ∈ box x₀ y₀ n, Harm u q.1 q.2) :
    W (D u) x₀ y₀ n ≤ 3 * (W u x₀ y₀ (n + 2) - W u x₀ y₀ n) := by
  have s₁ := sum_shift_le (fun x y => u x y ^ 2) (fun _ _ => sq_nonneg _) (a := -1) (b := -1)
    (by norm_num) (by norm_num) x₀ y₀ n
  have s₂ := sum_shift_le (fun x y => u x y ^ 2) (fun _ _ => sq_nonneg _) (a := 2) (b := -1)
    (by norm_num) (by norm_num) x₀ y₀ n
  have s₃ := sum_shift_le (fun x y => u x y ^ 2) (fun _ _ => sq_nonneg _) (a := -1) (b := 2)
    (by norm_num) (by norm_num) x₀ y₀ n
  simp only [← sub_eq_add_neg] at s₁ s₂ s₃
  have point : ∀ q ∈ box x₀ y₀ n, (u (q.1 - 1) (q.2 - 1) - u q.1 q.2) ^ 2 ≤
      u (q.1 - 1) (q.2 - 1) ^ 2 + u (q.1 + 2) (q.2 - 1) ^ 2 + u (q.1 - 1) (q.2 + 2) ^ 2 -
        3 * u q.1 q.2 ^ 2 := by
    intro q hq
    have hq := h q hq
    unfold Harm at hq
    have id : (u (q.1 - 1) (q.2 - 1) - u q.1 q.2) ^ 2 + (u (q.1 + 2) (q.2 - 1) - u q.1 q.2) ^ 2 +
        (u (q.1 - 1) (q.2 + 2) - u q.1 q.2) ^ 2 = u (q.1 - 1) (q.2 - 1) ^ 2 +
          u (q.1 + 2) (q.2 - 1) ^ 2 + u (q.1 - 1) (q.2 + 2) ^ 2 - 3 * u q.1 q.2 ^ 2 := by
      linear_combination (2 * u q.1 q.2) * hq
    linarith [sq_nonneg (u (q.1 + 2) (q.2 - 1) - u q.1 q.2),
      sq_nonneg (u (q.1 - 1) (q.2 + 2) - u q.1 q.2)]
  simp only [W, D]
  calc ∑ q ∈ box x₀ y₀ n, (u (q.1 - 1) (q.2 - 1) - u q.1 q.2) ^ 2
      ≤ ∑ q ∈ box x₀ y₀ n, (u (q.1 - 1) (q.2 - 1) ^ 2 + u (q.1 + 2) (q.2 - 1) ^ 2 +
          u (q.1 - 1) (q.2 + 2) ^ 2 - 3 * u q.1 q.2 ^ 2) := Finset.sum_le_sum point
    _ = ∑ q ∈ box x₀ y₀ n, u (q.1 - 1) (q.2 - 1) ^ 2 +
          ∑ q ∈ box x₀ y₀ n, u (q.1 + 2) (q.2 - 1) ^ 2 +
          ∑ q ∈ box x₀ y₀ n, u (q.1 - 1) (q.2 + 2) ^ 2 - 3 * ∑ q ∈ box x₀ y₀ n, u q.1 q.2 ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 3 * (∑ q ∈ box x₀ y₀ (n + 2), u q.1 q.2 ^ 2 - ∑ q ∈ box x₀ y₀ n, u q.1 q.2 ^ 2) := by
      linarith

/-- Averaging over `L` frames. -/
theorem telescope {L : ℕ} (h : ∀ q ∈ box x₀ y₀ (n + 2 * L), Harm u q.1 q.2) :
    (L : ℤ) * W (D u) x₀ y₀ n ≤ 3 * W u x₀ y₀ (n + 2 * L) := by
  have step : ∀ i ∈ Finset.range L, W (D u) x₀ y₀ n ≤
      3 * (W u x₀ y₀ (n + 2 * (i + 1)) - W u x₀ y₀ (n + 2 * i)) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have e := energy_le (u := u) (x₀ := x₀) (y₀ := y₀) (n := n + 2 * i)
      fun q hq => h q (box_subset (by omega) hq)
    rw [show n + 2 * (i + 1) = n + 2 * i + 2 by ring]
    exact (W_mono (D u) x₀ y₀ (by omega)).trans e
  have key := Finset.sum_le_sum step
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_range_sub (fun i => W u x₀ y₀ (n + 2 * i))] at key
  have h₀ := W_nonneg u x₀ y₀ (n + 2 * 0)
  linarith

theorem harm_iterate {K : ℕ} (h : ∀ q ∈ box x₀ y₀ K, Harm u q.1 q.2) (j : ℕ) :
    j ≤ K → ∀ q ∈ box x₀ y₀ (K - j), Harm (D^[j] u) q.1 q.2 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    intro hj q hq
    rw [Function.iterate_succ_apply']
    refine Harm.D (ih (by omega) q (box_subset (by omega) hq))
      (ih (by omega) (q.1 - 1, q.2 - 1) ?_)
    simp only [box, Finset.mem_product, Finset.mem_Icc] at hq ⊢
    omega

/-- The energy of the `j`-th difference. -/
theorem iterate_energy {K L : ℕ} (h : ∀ q ∈ box x₀ y₀ K, Harm u q.1 q.2) (j : ℕ) :
    ∀ n : ℕ, n + 2 * L * j + j ≤ K →
      (L : ℤ) ^ j * W (D^[j] u) x₀ y₀ n ≤ 3 ^ j * W u x₀ y₀ (n + 2 * L * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro n hn
    have e : n + 2 * L * (j + 1) = n + 2 * L + 2 * L * j := by ring
    have hK : n + 2 * L + 2 * L * j + j + 1 ≤ K := by omega
    have tel := telescope (u := D^[j] u) (x₀ := x₀) (y₀ := y₀) (n := n) (L := L)
      fun q hq => harm_iterate h j (by omega) q (box_subset (by omega) hq)
    have ih' := ih (n + 2 * L) (by omega)
    rw [Function.iterate_succ_apply', e, pow_succ, pow_succ]
    calc (L : ℤ) ^ j * L * W (D (D^[j] u)) x₀ y₀ n
        = (L : ℤ) ^ j * (L * W (D (D^[j] u)) x₀ y₀ n) := by ring
      _ ≤ (L : ℤ) ^ j * (3 * W (D^[j] u) x₀ y₀ (n + 2 * L)) :=
        mul_le_mul_of_nonneg_left tel (by positivity)
      _ = 3 * ((L : ℤ) ^ j * W (D^[j] u) x₀ y₀ (n + 2 * L)) := by ring
      _ ≤ 3 * (3 ^ j * W u x₀ y₀ (n + 2 * L + 2 * L * j)) :=
        mul_le_mul_of_nonneg_left ih' (by norm_num)
      _ = 3 ^ j * 3 * W u x₀ y₀ (n + 2 * L + 2 * L * j) := by ring

/-- **The `k`-th difference of a harmonic function vanishes** if the function is small compared
with the size of the square on which it is harmonic. -/
theorem iterate_D_eq_zero {k L H : ℕ} (harm : ∀ q ∈ box x₀ y₀ (2 * L * k + k), Harm u q.1 q.2)
    (bound : ∀ q ∈ box x₀ y₀ (2 * L * k), |u q.1 q.2| ≤ H)
    (small : 3 ^ k * ((4 * L * k + 1) ^ 2 * H ^ 2) < L ^ k) : D^[k] u x₀ y₀ = 0 := by
  by_contra hne
  have key := iterate_energy (L := L) harm k 0 (by omega)
  rw [zero_add] at key
  have single : D^[k] u x₀ y₀ ^ 2 ≤ W (D^[k] u) x₀ y₀ 0 :=
    Finset.single_le_sum (f := fun q : ℤ × ℤ => D^[k] u q.1 q.2 ^ 2) (fun q _ => sq_nonneg _)
      (a := (x₀, y₀)) (by simp [box])
  have one : 1 ≤ D^[k] u x₀ y₀ ^ 2 := by
    have ne : D^[k] u x₀ y₀ ≠ 0 := hne
    have : 0 < D^[k] u x₀ y₀ ^ 2 := by positivity
    linarith
  have bd := W_le bound
  have e : (2 * ((2 * L * k : ℕ) : ℤ) + 1) ^ 2 * (H : ℤ) ^ 2 = (4 * L * k + 1) ^ 2 * H ^ 2 := by
    push_cast
    ring
  rw [e] at bd
  have small' : (3 : ℤ) ^ k * ((4 * L * k + 1) ^ 2 * H ^ 2) < (L : ℤ) ^ k := by exact_mod_cast small
  have hL : (0 : ℤ) ≤ (L : ℤ) ^ k := by positivity
  linarith [mul_le_mul_of_nonneg_left single hL, mul_le_mul_of_nonneg_left one hL,
    mul_le_mul_of_nonneg_left bd (show (0 : ℤ) ≤ 3 ^ k by positivity)]

/-! ### Sums along the rows -/

/-- The sum of three neighbours in a row. -/
def S (u : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ := u x y + u (x + 1) y + u (x + 2) y

theorem Rel.S (h₀ : Rel u x y) (h₁ : Rel u (x + 1) y) (h₂ : Rel u (x + 2) y) : Rel (S u) x y := by
  unfold Rel Repeats.S at *
  rw [show x + 1 + 1 = x + 2 by ring] at h₁ ⊢
  rw [show x + 2 + 1 = x + 1 + 2 by ring] at h₂
  linarith

theorem rel_iterate_S (k : ℕ) :
    ∀ x : ℤ, (∀ a, x ≤ a → a ≤ x + 2 * k → Rel u a y) → Rel (S^[k] u) x y := by
  induction k with
  | zero => exact fun x h => h x le_rfl (by simp)
  | succ k ih =>
    intro x h
    rw [Function.iterate_succ_apply']
    exact Rel.S (ih x fun a h₁ h₂ => h a h₁ (by omega))
      (ih (x + 1) fun a h₁ h₂ => h a (by omega) (by omega))
      (ih (x + 2) fun a h₁ h₂ => h a (by omega) (by omega))

/-- In the rows `E³ - 1 = (E - 1) (1 + E + E²)`. -/
theorem add_three_sub (u : ℤ → ℤ → ℤ) (x y : ℤ) :
    u (x + 3) y - u x y = S u (x + 1) y - S u x y := by
  unfold S
  rw [show x + 1 + 1 = x + 2 by ring, show x + 1 + 2 = x + 3 by ring]
  ring

/-- Where the sums of three neighbours in a row vanish, the function has period three in the
row. -/
theorem add_three_of_S_eq_zero (h₀ : S u x y = 0) (h₁ : S u (x + 1) y = 0) :
    u (x + 3) y = u x y := by
  have h := add_three_sub u x y
  rw [h₀, h₁] at h
  linarith

/-- There a step upwards is two steps to the right. -/
theorem up_of_S_eq_zero (h : Rel u x y) (h₀ : S u x y = 0) : u x (y + 1) = u (x + 2) y := by
  unfold Rel at h
  unfold S at h₀
  linarith

theorem D_eq (h : Rel u x (y - 1)) : D u x y = S u (x - 1) (y - 1) := by
  unfold Rel at h
  unfold D Repeats.S
  rw [sub_add_cancel] at h
  rw [sub_add_cancel, show x - 1 + 2 = x + 1 by ring]
  linarith

/-- The differences along the diagonal are the sums along the rows. -/
theorem iterate_D_eq (k : ℕ) : ∀ x y : ℤ,
    (∀ a b, x - k ≤ a → a ≤ x + k → y - k ≤ b → b ≤ y - 1 → Rel u a b) →
      D^[k] u x y = S^[k] u (x - k) (y - k) := by
  induction k with
  | zero => intro x y _; simp
  | succ k ih =>
    intro x y h
    have rel : Rel (S^[k] u) (x - k) (y - k - 1) :=
      rel_iterate_S k _ fun a h₁ h₂ => h a _ (by omega) (by omega) (by omega) (by omega)
    have e := D_eq rel
    unfold D at e
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', D,
      ih x y fun a b h₁ h₂ h₃ h₄ => h a b (by omega) (by omega) (by omega) h₄,
      ih (x - 1) (y - 1) fun a b h₁ h₂ h₃ h₄ => h a b (by omega) (by omega) (by omega) (by omega),
      show x - 1 - (k : ℤ) = x - k - 1 by ring, show y - 1 - (k : ℤ) = y - k - 1 by ring,
      show x - ((k + 1 : ℕ) : ℤ) = x - k - 1 by push_cast; ring,
      show y - ((k + 1 : ℕ) : ℤ) = y - k - 1 by push_cast; ring]
    exact e

end Repeats
