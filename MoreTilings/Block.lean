module

public import MoreTilings.Partition
import Mathlib.Tactic

/-!
# Consecutive squares in one block

For odd `k` the squares of sides `L₀, …, L₀ + k² - 1` can be put into a `k × k` array without gaps:
at each inner grid point the four squares meet along a common vertical or a common horizontal
line. With a margin of width about `8 T` around it the array fills a square of side
`k L₀ + 16 T`, and the margin is cut into rectangles with sides at least `T`.

`array_partition` is the general reason why such arrays have no gaps and no overlaps.
-/

@[expose] public section

namespace MoreTilings
open Finset SquareTilings

/-! ### Arrays -/

/-- In the sum over all cells of an array, the terms at an inner grid point cancel if the
vertical or the horizontal lines through it agree. -/
theorem array_sum (n : ℕ) (a b : ℕ → ℕ → ℤ) (A B : ℤ) (ha₀ : ∀ j, a 0 j = A)
    (ha₁ : ∀ j, a (n + 1) j = 0) (hb₀ : ∀ i, b i 0 = B) (hb₁ : ∀ i, b i (n + 1) = 0)
    (h : ∀ i < n, ∀ j < n, a (i + 1) (j + 1) = a (i + 1) j ∨ b (i + 1) (j + 1) = b i (j + 1)) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (a i j - a (i + 1) j) * (b i j - b i (j + 1)) = A * B := by
  have e₁ : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i j * b i j =
      ∑ i ∈ range n, ∑ j ∈ range n, a (i + 1) (j + 1) * b (i + 1) (j + 1) +
        ∑ i ∈ range n, a (i + 1) 0 * B + ∑ j ∈ range n, A * b 0 (j + 1) + A * B := by
    rw [sum_range_succ']
    simp only [sum_range_succ' _ n, sum_add_distrib, ha₀, hb₀]
    ring
  have e₂ : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a (i + 1) j * b i j =
      ∑ i ∈ range n, ∑ j ∈ range n, a (i + 1) (j + 1) * b i (j + 1) +
        ∑ i ∈ range n, a (i + 1) 0 * B := by
    rw [sum_range_succ]
    simp only [sum_range_succ' _ n, sum_add_distrib, ha₁, hb₀, zero_mul, sum_const_zero, add_zero]
  have e₃ : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i j * b i (j + 1) =
      ∑ i ∈ range n, ∑ j ∈ range n, a (i + 1) j * b (i + 1) (j + 1) +
        ∑ j ∈ range n, A * b 0 (j + 1) := by
    rw [sum_range_succ']
    simp only [sum_range_succ _ n, ha₀, hb₁, mul_zero, add_zero]
  have e₄ : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a (i + 1) j * b i (j + 1) =
      ∑ i ∈ range n, ∑ j ∈ range n, a (i + 1) j * b i (j + 1) := by
    rw [sum_range_succ]
    simp only [sum_range_succ _ n, ha₁, hb₁, mul_zero, zero_mul, sum_const_zero, add_zero]
  have e₅ : ∑ i ∈ range n, ∑ j ∈ range n, a (i + 1) (j + 1) * b (i + 1) (j + 1) -
      ∑ i ∈ range n, ∑ j ∈ range n, a (i + 1) (j + 1) * b i (j + 1) -
      ∑ i ∈ range n, ∑ j ∈ range n, a (i + 1) j * b (i + 1) (j + 1) +
      ∑ i ∈ range n, ∑ j ∈ range n, a (i + 1) j * b i (j + 1) = 0 := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rcases h i (mem_range.1 hi) j (mem_range.1 hj) with e | e <;> rw [e] <;> ring
  have e₆ : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (a i j - a (i + 1) j) * (b i j - b i (j + 1)) =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i j * b i j -
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a (i + 1) j * b i j -
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i j * b i (j + 1) +
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a (i + 1) j * b i (j + 1) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e₆, e₁, e₂, e₃, e₄]
  linarith

/-- Cell `(i, j)` of an array: its left side is on the line `x i j`, its right side on
`x (i + 1) j`, its lower and upper sides on `y i j` and `y i (j + 1)`. -/
def arrayRect (m : ℕ) (x y : ℕ → ℕ → ℕ) (p : Fin m × Fin m) : Rect :=
  ⟨x p.1 p.2, y p.1 p.2, x (p.1 + 1) p.2 - x p.1 p.2, y p.1 (p.2 + 1) - y p.1 p.2⟩

theorem array_partition (n W H : ℕ) (x y : ℕ → ℕ → ℕ) (hx₀ : ∀ j, x 0 j = 0)
    (hx₁ : ∀ j, x (n + 1) j = W) (hy₀ : ∀ i, y i 0 = 0) (hy₁ : ∀ i, y i (n + 1) = H)
    (hx : ∀ i ≤ n, ∀ j, x i j ≤ x (i + 1) j) (hy : ∀ i, ∀ j ≤ n, y i j ≤ y i (j + 1))
    (h : ∀ i < n, ∀ j < n, x (i + 1) (j + 1) = x (i + 1) j ∨ y (i + 1) (j + 1) = y i (j + 1)) :
    IsPartition W H (arrayRect (n + 1) x y) := by
  classical
  have hxW (j d i : ℕ) (e : i + d = n + 1) : x i j ≤ W := by
    induction d generalizing i with
    | zero => rw [← hx₁ j, ← e, Nat.add_zero]
    | succ d ih => exact (hx i (by omega) j).trans (ih (i + 1) (by omega))
  have hyH (i d j : ℕ) (e : j + d = n + 1) : y i j ≤ H := by
    induction d generalizing j with
    | zero => rw [← hy₁ i, ← e, Nat.add_zero]
    | succ d ih => exact (hy i j (by omega)).trans (ih (j + 1) (by omega))
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have h1 := hx i (by omega) j
    have h2 := hy i j (by omega)
    have h3 := hxW j (n - i) (i + 1) (by omega)
    have h4 := hyH i (n - j) (j + 1) (by omega)
    simp only [arrayRect]
    omega
  · intro u v hu hv
    have key := array_sum n (fun i j => if x i j ≤ u then 1 else 0)
      (fun i j => if y i j ≤ v then 1 else 0) 1 1 (by simp [hx₀])
      (by simp [hx₁, hu]) (by simp [hy₀]) (by simp [hy₁, hv]) (by
        intro i hi j hj
        rcases h i hi j hj with e | e
        · exact Or.inl (by rw [e])
        · exact Or.inr (by rw [e]))
    have term (p : Fin (n + 1) × Fin (n + 1)) :
        ((if x p.1 p.2 ≤ u then 1 else 0 : ℤ) - if x (p.1 + 1) p.2 ≤ u then 1 else 0) *
          ((if y p.1 p.2 ≤ v then 1 else 0) - if y p.1 (p.2 + 1) ≤ v then 1 else 0) =
        if (arrayRect (n + 1) x y p).Contains u v then 1 else 0 := by
      have h1 := hx p.1 (by omega) p.2
      have h2 := hy p.1 p.2 (by omega)
      unfold Rect.Contains arrayRect
      dsimp only
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (n + 1), _)] at key
    simp only [← Fin.sum_univ_eq_sum_range] at key
    rw [← Fintype.sum_prod_type'] at key
    rw [sum_congr rfl fun p _ => term p, sum_boole] at key
    obtain ⟨p, hp⟩ := card_eq_one.mp
      (show #{p | (arrayRect (n + 1) x y p).Contains u v} = 1 by exact_mod_cast key)
    have mem (q : Fin (n + 1) × Fin (n + 1)) :
        (arrayRect (n + 1) x y q).Contains u v ↔ q = p := by
      rw [← mem_singleton, ← hp, mem_filter_univ]
    exact ⟨p, (mem p).2 rfl, fun q hq => (mem q).1 hq⟩

/-! ### The sides in the array -/

/-- The side of the square in column `u` and row `v`. -/
def side (k L₀ u v : ℕ) : ℕ :=
  L₀ + if Even (u + v) then (k - 1 - u) * k + v else (k - 1 - v) * k + (k - 1 - u)

theorem side_cast {k u v : ℕ} (L₀ : ℕ) (hu : u < k) (hv : v < k) : (side k L₀ u v : ℤ) =
    L₀ + if Even (u + v) then ((k : ℤ) - 1 - u) * k + v
      else ((k : ℤ) - 1 - v) * k + (k - 1 - u) := by
  have h1 : ((k - 1 - u : ℕ) : ℤ) = k - 1 - u := by omega
  have h2 : ((k - 1 - v : ℕ) : ℤ) = k - 1 - v := by omega
  unfold side
  split_ifs <;> push_cast [h1, h2] <;> ring

theorem side_bounds {k u v : ℕ} (L₀ : ℕ) (hu : u < k) (hv : v < k) :
    L₀ ≤ side k L₀ u v ∧ side k L₀ u v < L₀ + k ^ 2 := by
  have key (a b : ℕ) (ha : a < k) (hb : b < k) : a * k + b < k ^ 2 := by
    have : (a + 1) * k ≤ k * k := Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, one_mul] at this
    rw [sq]
    omega
  have h1 := key (k - 1 - u) v (by omega) hv
  have h2 := key (k - 1 - v) (k - 1 - u) (by omega) (by omega)
  unfold side
  split_ifs <;> omega

/-- The sides in the array are different. -/
theorem side_injective {k L₀ u v u' v' : ℕ} (hk : Odd k) (hu : u < k) (hv : v < k) (hu' : u' < k)
    (hv' : v' < k) (h : side k L₀ u v = side k L₀ u' v') : u = u' ∧ v = v' := by
  have digits {a b a' b' : ℕ} (hb : b < k) (hb' : b' < k) (e : a * k + b = a' * k + b') :
      a = a' ∧ b = b' := by
    have h1 := congrArg (· / k) e
    have h2 := congrArg (· % k) e
    have hk0 : 0 < k := by omega
    simp only [Nat.mul_comm _ k, Nat.mul_add_div hk0, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb',
      Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb', add_zero] at h1 h2
    exact ⟨h1, h2⟩
  -- the parity of a side shows which of the two formulas was used
  have parity {u v : ℕ} (hu : u < k) (hv : v < k) :
      Even (side k L₀ u v + L₀) ↔ Even (u + v) := by
    obtain ⟨c, rfl⟩ := hk
    have h1 := side_cast L₀ hu hv
    rw [← Int.even_natCast, ← Int.even_natCast (u + v)]
    push_cast at h1 ⊢
    rw [h1]
    have shift (a m : ℤ) : Even (a + 2 * m) ↔ Even a := by simp [Int.even_add]
    split_ifs with e
    · rw [← shift ((u : ℤ) + v) (L₀ + 2 * c ^ 2 + c - u * c - u)]
      ring_nf
    · rw [← shift ((u : ℤ) + v) (L₀ + 2 * c ^ 2 + 2 * c - v * c - v - u)]
      ring_nf
  have hp : Even (u + v) ↔ Even (u' + v') := by rw [← parity hu hv, h, parity hu' hv']
  unfold side at h
  by_cases e : Even (u + v)
  · rw [ite_eq_left e, ite_eq_left (hp.1 e)] at h
    have := digits hv hv' (Nat.add_left_cancel h)
    omega
  · rw [ite_eq_right e, ite_eq_right (mt hp.2 e)] at h
    have := digits (by omega) (by omega) (Nat.add_left_cancel h)
    omega

theorem image_side {k : ℕ} (hk : Odd k) (L₀ : ℕ) :
    (univ : Finset (Fin k × Fin k)).image (fun p => side k L₀ p.1 p.2) = Ico L₀ (L₀ + k ^ 2) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro n hn
    obtain ⟨p, -, rfl⟩ := mem_image.1 hn
    exact mem_Ico.2 (side_bounds L₀ p.1.isLt p.2.isLt)
  · rw [card_image_of_injective _ fun p q e => ?_]
    · simp [sq]
    · obtain ⟨h1, h2⟩ := side_injective hk p.1.isLt p.2.isLt q.1.isLt q.2.isLt e
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-! ### The lines of the array -/

/-- The vertical line on the left of the square `(u, v)`. -/
def lineX (k L₀ M u v : ℕ) : ℕ :=
  M + (∑ j ∈ range v, if Even j then j * (k + 1) + 1 else 0) + ∑ i ∈ range u, side k L₀ i v

/-- The horizontal line below the square `(u, v)`. -/
def lineY (k L₀ M u v : ℕ) : ℕ :=
  M + (∑ i ∈ range u, if Even i then 0 else (i + 2) * k - 1 - i) + ∑ j ∈ range v, side k L₀ u j

theorem lineX_succ (k L₀ M u v : ℕ) :
    lineX k L₀ M (u + 1) v = lineX k L₀ M u v + side k L₀ u v := by
  simp only [lineX, sum_range_succ]
  omega

theorem lineY_succ (k L₀ M u v : ℕ) :
    lineY k L₀ M u (v + 1) = lineY k L₀ M u v + side k L₀ u v := by
  simp only [lineY, sum_range_succ]
  omega

/-- The vertical lines of the rows `v` and `v + 1` agree at every second grid point. -/
theorem lineX_eq {k v : ℕ} (L₀ M : ℕ) (hv : v + 1 < k) (u : ℕ) (hu : u ≤ k) (h : Odd (u + v)) :
    lineX k L₀ M u (v + 1) = lineX k L₀ M u v := by
  induction u using Nat.twoStepInduction with
  | zero =>
    have : ¬Even v := by simpa using h
    simp [lineX, sum_range_succ, this]
  | one =>
    have e : Even v := by rw [Nat.odd_iff] at h; rw [Nat.even_iff]; omega
    have e' : ¬Even (0 + (v + 1)) := by rw [Nat.even_iff] at e ⊢; omega
    have h1 := side_cast L₀ (show 0 < k by omega) (show v < k by omega)
    have h2 := side_cast L₀ (show 0 < k by omega) hv
    rw [ite_eq_left (by simpa using e)] at h1
    rw [ite_eq_right e'] at h2
    simp only [lineX, sum_range_succ, range_zero, sum_empty, zero_add, ite_eq_left e]
    zify
    rw [h1, h2]
    push_cast
    ring
  | more u ih _ =>
    have h0 : Odd (u + v) := by rw [Nat.odd_iff] at h ⊢; omega
    have e1 : ¬Even (u + v) := by rwa [Nat.not_even_iff_odd]
    have e2 : Even (u + 1 + v) := by rw [Nat.odd_iff] at h0; rw [Nat.even_iff]; omega
    have e3 : Even (u + (v + 1)) := by rw [Nat.even_iff] at e2 ⊢; omega
    have e4 : ¬Even (u + 1 + (v + 1)) := by rw [Nat.even_iff] at e2 ⊢; omega
    have h1 := side_cast L₀ (show u < k by omega) (show v < k by omega)
    have h2 := side_cast L₀ (show u + 1 < k by omega) (show v < k by omega)
    have h3 := side_cast L₀ (show u < k by omega) hv
    have h4 := side_cast L₀ (show u + 1 < k by omega) hv
    rw [ite_eq_right e1] at h1
    rw [ite_eq_left e2] at h2
    rw [ite_eq_left e3] at h3
    rw [ite_eq_right e4] at h4
    have pair : side k L₀ u (v + 1) + side k L₀ (u + 1) (v + 1) =
        side k L₀ u v + side k L₀ (u + 1) v := by
      zify
      rw [h1, h2, h3, h4]
      push_cast
      ring
    rw [show u + 2 = u + 1 + 1 from rfl]
    simp only [lineX_succ, ih (by omega) h0]
    omega

/-- The horizontal lines of the columns `u` and `u + 1` agree at the other grid points. -/
theorem lineY_eq {k u : ℕ} (L₀ M : ℕ) (hu : u + 1 < k) (v : ℕ) (hv : v ≤ k) (h : Even (u + v)) :
    lineY k L₀ M (u + 1) v = lineY k L₀ M u v := by
  induction v using Nat.twoStepInduction with
  | zero =>
    have : Even u := by simpa using h
    simp [lineY, sum_range_succ, this]
  | one =>
    have e : ¬Even u := by rw [Nat.even_iff] at h ⊢; omega
    have h1 := side_cast L₀ (show u < k by omega) (show 0 < k by omega)
    have h2 := side_cast L₀ hu (show 0 < k by omega)
    rw [ite_eq_right (by simpa using e)] at h1
    rw [ite_eq_left (by simpa using h)] at h2
    have h3 : (((u + 2) * k - 1 - u : ℕ) : ℤ) = ((u : ℤ) + 2) * k - 1 - u := by
      have : u + 2 ≤ (u + 2) * k := Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only [lineY, sum_range_succ, range_zero, sum_empty, zero_add, ite_eq_right e]
    zify
    rw [h1, h2, h3]
    push_cast
    ring
  | more v ih _ =>
    have h0 : Even (u + v) := by rw [Nat.even_iff] at h ⊢; omega
    have e2 : ¬Even (u + (v + 1)) := by rw [Nat.even_iff] at h0 ⊢; omega
    have e3 : ¬Even (u + 1 + v) := by rw [Nat.even_iff] at h0 ⊢; omega
    have e4 : Even (u + 1 + (v + 1)) := by rw [Nat.even_iff] at h0 ⊢; omega
    have h1 := side_cast L₀ (show u < k by omega) (show v < k by omega)
    have h2 := side_cast L₀ (show u < k by omega) (show v + 1 < k by omega)
    have h3 := side_cast L₀ hu (show v < k by omega)
    have h4 := side_cast L₀ hu (show v + 1 < k by omega)
    rw [ite_eq_left h0] at h1
    rw [ite_eq_right e2] at h2
    rw [ite_eq_right e3] at h3
    rw [ite_eq_left e4] at h4
    have pair : side k L₀ (u + 1) v + side k L₀ (u + 1) (v + 1) =
        side k L₀ u v + side k L₀ u (v + 1) := by
      zify
      rw [h1, h2, h3, h4]
      push_cast
      ring
    rw [show v + 2 = v + 1 + 1 from rfl]
    simp only [lineY_succ, ih (by omega) h0]
    omega

private theorem sum_side_le {k : ℕ} (L₀ m : ℕ) (f : ℕ → ℕ) (hm : m ≤ k)
    (hf : ∀ i < k, f i < L₀ + k ^ 2) : ∑ i ∈ range m, f i ≤ k * L₀ + k ^ 3 := by
  calc
    ∑ i ∈ range m, f i ≤ ∑ _i ∈ range m, (L₀ + k ^ 2) :=
      sum_le_sum fun i hi => (hf i (by have := mem_range.1 hi; omega)).le
    _ = m * (L₀ + k ^ 2) := by simp
    _ ≤ k * (L₀ + k ^ 2) := Nat.mul_le_mul_right _ hm
    _ = k * L₀ + k ^ 3 := by ring

private theorem sum_shift_le {k : ℕ} (m : ℕ) (f : ℕ → ℕ) (hm : m < k)
    (hf : ∀ i, i + 1 < k → f i ≤ k ^ 2) : ∑ i ∈ range m, f i ≤ k ^ 3 := by
  calc
    ∑ i ∈ range m, f i ≤ ∑ _i ∈ range m, k ^ 2 :=
      sum_le_sum fun i hi => hf i (by have := mem_range.1 hi; omega)
    _ = m * k ^ 2 := by simp
    _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hm.le
    _ = k ^ 3 := by ring

theorem lineX_bounds {k u v : ℕ} (L₀ M : ℕ) (hu : u ≤ k) (hv : v < k) :
    M ≤ lineX k L₀ M u v ∧ lineX k L₀ M u v ≤ M + k * L₀ + 2 * k ^ 3 := by
  have h1 := sum_side_le L₀ u (fun i => side k L₀ i v) hu fun i hi => (side_bounds L₀ hi hv).2
  have h2 := sum_shift_le v (fun j => if Even j then j * (k + 1) + 1 else 0) hv fun i hi => by
    split_ifs
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hi
      nlinarith
    · exact Nat.zero_le _
  unfold lineX
  omega

theorem lineY_bounds {k u v : ℕ} (L₀ M : ℕ) (hu : u < k) (hv : v ≤ k) :
    M ≤ lineY k L₀ M u v ∧ lineY k L₀ M u v ≤ M + k * L₀ + 2 * k ^ 3 := by
  have h1 := sum_side_le L₀ v (fun j => side k L₀ u j) hv fun i hi => (side_bounds L₀ hu hi).2
  have h2 := sum_shift_le u (fun i => if Even i then 0 else (i + 2) * k - 1 - i) hu fun i hi => by
    split_ifs
    · exact Nat.zero_le _
    · have : (i + 2) * k ≤ k * k + k := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have h3 : (i + 2) * k ≤ k * k ∨ i + 2 = k + 1 := by
        rcases Nat.lt_or_ge (i + 2) (k + 1) with h | h
        · exact Or.inl (Nat.mul_le_mul_right _ (by omega))
        · omega
      rw [sq]
      omega
  unfold lineY
  omega

/-! ### The block with its margin -/

/-- The index `(i, j)` of an array with a margin belongs to an inner cell. -/
def IsInner (k : ℕ) (p : Fin (k + 2) × Fin (k + 2)) : Prop :=
  (1 ≤ p.1.val ∧ p.1.val ≤ k) ∧ 1 ≤ p.2.val ∧ p.2.val ≤ k

instance (k : ℕ) : DecidablePred (IsInner k) := fun p => by
  unfold IsInner
  infer_instance

/-- The inner cells form a `k × k` array. -/
def innerEquiv (k : ℕ) : Fin k × Fin k ≃ {p // IsInner k p} where
  toFun p := ⟨(⟨p.1 + 1, by omega⟩, ⟨p.2 + 1, by omega⟩), by unfold IsInner; dsimp only; omega⟩
  invFun p := (⟨p.1.1 - 1, by have := p.2; unfold IsInner at this; omega⟩,
    ⟨p.1.2 - 1, by have := p.2; unfold IsInner at this; omega⟩)
  left_inv p := by ext <;> simp
  right_inv p := by
    have := p.2
    unfold IsInner at this
    ext <;> simp <;> omega

/-- The vertical lines with the two walls of the block. -/
def wallX (k L₀ T i j : ℕ) : ℕ :=
  if i = 0 then 0 else if i = k + 2 then k * L₀ + 16 * T
    else lineX k L₀ (8 * T) (i - 1) (min (j - 1) (k - 1))

/-- The horizontal lines with the two walls of the block. -/
def wallY (k L₀ T i j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = k + 2 then k * L₀ + 16 * T
    else lineY k L₀ (8 * T) (min (i - 1) (k - 1)) (j - 1)

theorem wallX_succ {k i : ℕ} (hi : i < k + 1) (L₀ T j : ℕ) :
    wallX k L₀ T (i + 1) j = lineX k L₀ (8 * T) i (min (j - 1) (k - 1)) := by
  unfold wallX
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

theorem wallY_succ {k j : ℕ} (hj : j < k + 1) (L₀ T i : ℕ) :
    wallY k L₀ T i (j + 1) = lineY k L₀ (8 * T) (min (i - 1) (k - 1)) j := by
  unfold wallY
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

/-- Consecutive vertical lines have distance at least `T`. -/
theorem wallX_step {k L₀ T i : ℕ} (hk : 1 ≤ k) (hT : k ^ 3 ≤ T) (hL : T ≤ L₀) (hi : i ≤ k + 1)
    (j : ℕ) : wallX k L₀ T i j + T ≤ wallX k L₀ T (i + 1) j := by
  have hj : min (j - 1) (k - 1) < k := by omega
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have h1 := (lineX_bounds L₀ (8 * T) (Nat.zero_le k) hj).1
    have h2 : wallX k L₀ T 0 j = 0 := by simp [wallX]
    rw [h2, wallX_succ (by omega)]
    omega
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h0
    rw [wallX_succ (by omega)]
    rcases Nat.lt_or_ge i k with h1 | h1
    · have := (side_bounds L₀ h1 hj).1
      rw [wallX_succ (by omega), lineX_succ]
      omega
    · obtain rfl : i = k := by omega
      have h2 := (lineX_bounds L₀ (8 * T) le_rfl hj).2
      have h3 : wallX i L₀ T (i + 1 + 1) j = i * L₀ + 16 * T := by simp [wallX]
      rw [h3]
      omega

/-- Consecutive horizontal lines have distance at least `T`. -/
theorem wallY_step {k L₀ T j : ℕ} (hk : 1 ≤ k) (hT : k ^ 3 ≤ T) (hL : T ≤ L₀) (hj : j ≤ k + 1)
    (i : ℕ) : wallY k L₀ T i j + T ≤ wallY k L₀ T i (j + 1) := by
  have hi : min (i - 1) (k - 1) < k := by omega
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · have h1 := (lineY_bounds L₀ (8 * T) hi (Nat.zero_le k)).1
    have h2 : wallY k L₀ T i 0 = 0 := by simp [wallY]
    rw [h2, wallY_succ (by omega)]
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h0
    rw [wallY_succ (by omega)]
    rcases Nat.lt_or_ge j k with h1 | h1
    · have := (side_bounds L₀ hi h1).1
      rw [wallY_succ (by omega), lineY_succ]
      omega
    · obtain rfl : j = k := by omega
      have h2 := (lineY_bounds L₀ (8 * T) hi le_rfl).2
      have h3 : wallY j L₀ T i (j + 1 + 1) = j * L₀ + 16 * T := by simp [wallY]
      rw [h3]
      omega

/-- At every inner grid point the vertical or the horizontal lines agree. -/
theorem wall_vertex {k L₀ T i j : ℕ} (hk : 1 ≤ k) (hi : i < k + 1) (hj : j < k + 1) :
    wallX k L₀ T (i + 1) (j + 1) = wallX k L₀ T (i + 1) j ∨
      wallY k L₀ T (i + 1) (j + 1) = wallY k L₀ T i (j + 1) := by
  rw [wallX_succ hi, wallX_succ hi, wallY_succ hj, wallY_succ hj, Nat.add_sub_cancel,
    Nat.add_sub_cancel]
  by_cases h1 : min j (k - 1) = min (j - 1) (k - 1)
  · exact Or.inl (by rw [h1])
  by_cases h2 : min i (k - 1) = min (i - 1) (k - 1)
  · exact Or.inr (by rw [h2])
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [show min (j + 1) (k - 1) = j + 1 by omega, show min (j + 1 - 1) (k - 1) = j by omega,
    show min (i + 1) (k - 1) = i + 1 by omega, show min (i + 1 - 1) (k - 1) = i by omega]
  rcases Nat.even_or_odd (i + (j + 1)) with e | e
  · exact Or.inr (lineY_eq L₀ _ (by omega) (j + 1) (by omega) e)
  · refine Or.inl (lineX_eq L₀ _ (by omega) (i + 1) (by omega) ?_)
    rw [Nat.odd_iff] at e ⊢
    omega

/-- **Consecutive squares in a block.** The square of side `k L₀ + 16 T` is tiled by the squares of
sides `L₀, …, L₀ + k² - 1` and some rectangles with sides at least `T`, which can be
filled with smaller squares. -/
theorem exists_block {k L₀ T : ℕ} (hk : Odd k) (hT : k ^ 3 ≤ T) (hL : T ≤ L₀) :
    ∃ (μ : Type) (_ : Fintype μ) (w h : μ → ℕ), (∀ q, T ≤ w q ∧ T ≤ h q) ∧
      ∑ q, w q * h q ≤ 32 * T * (k * L₀) + 256 * T ^ 2 ∧
      ∀ S : μ → Finset ℕ, (∀ q, TilesRect (w q) (h q) (S q)) →
        (∀ q q' x, x ∈ S q → x ∈ S q' → q = q') → (∀ q, ∀ x ∈ S q, x < L₀) →
        TilesRect (k * L₀ + 16 * T) (k * L₀ + 16 * T)
          (Ico L₀ (L₀ + k ^ 2) ∪ univ.biUnion S) := by
  classical
  have hk1 : 1 ≤ k := hk.pos
  have hT1 : 1 ≤ T := le_trans (Nat.one_le_pow _ _ hk1) hT
  let b := k * L₀ + 16 * T
  let R := arrayRect (k + 2) (wallX k L₀ T) (wallY k L₀ T)
  have hR : IsPartition b b R := array_partition (k + 1) b b _ _ (by simp [wallX])
    (by simp [wallX, b]) (by simp [wallY]) (by simp [wallY, b])
    (fun i hi j => by have := wallX_step hk1 hT hL hi j; omega)
    (fun i j hj => by have := wallY_step hk1 hT hL hj i; omega)
    fun i hi j hj => wall_vertex hk1 hi hj
  have hbig (p) : T ≤ (R p).w ∧ T ≤ (R p).h := by
    have h1 := wallX_step hk1 hT hL (i := p.1) (by omega) p.2
    have h2 := wallY_step hk1 hT hL (j := p.2) (by omega) p.1
    simp only [R, arrayRect]
    omega
  let e := (Equiv.sumCongr (innerEquiv k) (Equiv.refl {p // ¬IsInner k p})).trans
    (Equiv.sumCompl (IsInner k))
  have hinner (p : Fin k × Fin k) :
      (R (e (.inl p))).w = side k L₀ p.1 p.2 ∧ (R (e (.inl p))).h = side k L₀ p.1 p.2 := by
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := p
    have h1 : wallX k L₀ T (u + 1 + 1) (v + 1) =
        wallX k L₀ T (u + 1) (v + 1) + side k L₀ u v := by
      rw [wallX_succ (by omega), wallX_succ (by omega), lineX_succ,
        show min (v + 1 - 1) (k - 1) = v by omega]
    have h2 : wallY k L₀ T (u + 1) (v + 1 + 1) =
        wallY k L₀ T (u + 1) (v + 1) + side k L₀ u v := by
      rw [wallY_succ (by omega), wallY_succ (by omega), lineY_succ,
        show min (u + 1 - 1) (k - 1) = u by omega]
    change wallX k L₀ T (u + 1 + 1) (v + 1) - wallX k L₀ T (u + 1) (v + 1) = _ ∧
      wallY k L₀ T (u + 1) (v + 1 + 1) - wallY k L₀ T (u + 1) (v + 1) = _
    rw [h1, h2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact ⟨rfl, rfl⟩
  have hRe := hR.comp_equiv e
  refine ⟨{p // ¬IsInner k p}, inferInstance, fun q => (R q).w, fun q => (R q).h,
    fun q => hbig q, ?_, ?_⟩
  · have h1 := hRe.area_le
    rw [Fintype.sum_sum_type] at h1
    have h2 : (k * L₀) ^ 2 ≤ ∑ p : Fin k × Fin k,
        ((R ∘ e) (.inl p)).w * ((R ∘ e) (.inl p)).h := by
      calc
        (k * L₀) ^ 2 = ∑ _p : Fin k × Fin k, L₀ * L₀ := by simp; ring
        _ ≤ _ := sum_le_sum fun p _ => by
          have := (side_bounds L₀ p.1.isLt p.2.isLt).1
          rw [Function.comp_apply, (hinner p).1, (hinner p).2]
          exact Nat.mul_le_mul this this
    have h3 : b * b = (k * L₀) ^ 2 + (32 * T * (k * L₀) + 256 * T ^ 2) := by
      simp only [b]; ring
    have h4 : ∑ q : {p // ¬IsInner k p}, ((R ∘ e) (.inr q)).w * ((R ∘ e) (.inr q)).h =
        ∑ q : {p // ¬IsInner k p}, (R q).w * (R q).h := rfl
    change ∑ q : {p // ¬IsInner k p}, (R q).w * (R q).h ≤ _
    omega
  · intro S hS hd hsmall
    let S' : (Fin k × Fin k) ⊕ {p // ¬IsInner k p} → Finset ℕ :=
      Sum.elim (fun p => {side k L₀ p.1 p.2}) S
    have hge (p : Fin k × Fin k) := (side_bounds L₀ p.1.isLt p.2.isLt).1
    have h1 : TilesRect b b (univ.biUnion S') := by
      refine hRe.glue ?_ ?_
      · rintro (p | q)
        · rw [Function.comp_apply, (hinner p).1, (hinner p).2]
          exact tilesRect_self (by have := hge p; omega)
        · exact hS q
      · rintro (p | q) (p' | q') x hx hx'
        · have h1 : x = side k L₀ p.1 p.2 := mem_singleton.1 hx
          have h2 : x = side k L₀ p'.1 p'.2 := mem_singleton.1 hx'
          obtain ⟨g1, g2⟩ := side_injective hk p.1.isLt p.2.isLt p'.1.isLt p'.2.isLt
            (h1.symm.trans h2)
          rw [Prod.ext (Fin.ext g1) (Fin.ext g2)]
        · have h1 : x = side k L₀ p.1 p.2 := mem_singleton.1 hx
          have := hsmall q' x hx'
          have := hge p
          omega
        · have h1 : x = side k L₀ p'.1 p'.2 := mem_singleton.1 hx'
          have := hsmall q x hx
          have := hge p'
          omega
        · rw [hd q q' x hx hx']
    convert h1 using 1
    ext x
    rw [← image_side hk L₀]
    simp only [mem_union, mem_image, mem_biUnion, mem_univ, true_and, S', Sum.exists,
      Sum.elim_inl, Sum.elim_inr, mem_singleton, eq_comm]

end MoreTilings
