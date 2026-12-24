module

public import Repeats.Linear
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The half-plane: the third power of `1 + E + E²` does not kill the rows of a sector

If it does, the sides on a cone are a polynomial of degree two in the place. The values of its
quadratic part at the three directions `(1, 0)`, `(1, 1)`, `(0, 1)` have sum zero. If they vanish,
the sides are bounded by a linear function. If not, two of them have different signs, and on the
paths between the two rays the sides go from `t² / 4` to `-t² / 4` in steps of at most `C (t + 1)`.
So about `N log N` places have sides up to `N` (`false_of_path`), too many if every side is used at
most `M` times.
-/

@[expose] public section

namespace Repeats

/-- A sequence that goes down from `hi` to `lo` in steps of at most `δ` has `K` terms in between,
if `K δ ≤ hi - lo`. -/
theorem le_card_between (a : ℕ → ℤ) {t K : ℕ} {δ lo hi : ℤ} (hδ : 0 < δ)
    (steps : ∀ i < t, a i - a (i + 1) ≤ δ) (h₀ : hi ≤ a 0) (ht : a t ≤ lo)
    (hK : K * δ ≤ hi - lo) :
    K ≤ ((Finset.range (t + 1)).filter fun i => lo < a i ∧ a i ≤ hi).card := by
  have hit : ∀ l : ℕ, ∃ i, l < K → i ≤ t ∧ hi - (l + 1) * δ < a i ∧ a i ≤ hi - l * δ := by
    intro l
    by_cases hl : l < K
    · have le : ((l : ℤ) + 1) * δ ≤ K * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hδ.le
      have pos : (0 : ℤ) ≤ l * δ := mul_nonneg (Int.natCast_nonneg _) hδ.le
      have last : a t ≤ hi - l * δ := by linarith
      have ex : ∃ i, a i ≤ hi - l * δ := ⟨t, last⟩
      refine ⟨Nat.find ex, fun _ => ⟨Nat.find_min' ex last, ?_, Nat.find_spec ex⟩⟩
      rcases Nat.eq_zero_or_pos (Nat.find ex) with e | pos'
      · rw [e]
        linarith
      · have lt := not_le.1 (Nat.find_min ex (Nat.sub_lt pos' one_pos))
        have st := steps (Nat.find ex - 1) (by have := Nat.find_min' ex last; omega)
        rw [Nat.sub_add_cancel pos'] at st
        linarith
    · exact ⟨0, fun h => absurd h hl⟩
  choose idx hidx using hit
  refine (Finset.card_range K).symm.le.trans (Finset.card_le_card_of_injOn idx ?_ ?_)
  · intro l hl
    obtain ⟨h₁, h₂, h₃⟩ := hidx l (Finset.mem_range.1 hl)
    have le : ((l : ℤ) + 1) * δ ≤ K * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.1 hl) hδ.le
    have pos : (0 : ℤ) ≤ l * δ := mul_nonneg (Int.natCast_nonneg _) hδ.le
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
      by linarith, by linarith⟩)
  · have key : ∀ l l' : ℕ, l < K → l' < K → l < l' → idx l ≠ idx l' := by
      intro l l' hl hl' lt e
      obtain ⟨-, h₂, -⟩ := hidx l hl
      obtain ⟨-, -, h₃⟩ := hidx l' hl'
      have le : ((l : ℤ) + 1) * δ ≤ l' * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast lt) hδ.le
      rw [e] at h₂
      linarith
    intro l hl l' hl' e
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact key l l' (Finset.mem_range.1 hl) (Finset.mem_range.1 hl') lt e
    · exact key l' l (Finset.mem_range.1 hl') (Finset.mem_range.1 hl) lt e.symm

/-- Dyadic blocks: if `c t ≥ 4 ^ J / 2 ^ j` for `2 ^ j ≤ t < 2 ^ (j + 1)`, every block has sum at
least `4 ^ J`. -/
theorem mul_le_sum_blocks (c : ℕ → ℕ) {J j₀ j₁ : ℕ} (h : j₀ ≤ j₁) (hJ : j₁ ≤ 2 * J)
    (hc : ∀ j t, j₀ ≤ j → j < j₁ → 2 ^ j ≤ t → t < 2 ^ (j + 1) → 2 ^ (2 * J - j) ≤ c t) :
    (j₁ - j₀) * 4 ^ J ≤ ∑ t ∈ Finset.Ico (2 ^ j₀) (2 ^ j₁), c t := by
  induction j₁, h using Nat.le_induction with
  | base => simp
  | succ j₁ h ih =>
    have ih' := ih (by omega) fun j t a b => hc j t a (by omega)
    have blk := Finset.card_nsmul_le_sum (Finset.Ico (2 ^ j₁) (2 ^ (j₁ + 1))) c
      (2 ^ (2 * J - j₁)) fun t ht =>
        hc j₁ t h (by omega) (Finset.mem_Ico.1 ht).1 (Finset.mem_Ico.1 ht).2
    rw [Nat.card_Ico, smul_eq_mul, pow_succ, show 2 ^ j₁ * 2 - 2 ^ j₁ = 2 ^ j₁ by omega,
      ← pow_add, show j₁ + (2 * J - j₁) = 2 * J by omega, pow_mul,
      show (2 : ℕ) ^ 2 = 4 by norm_num] at blk
    rw [← Finset.sum_Ico_consecutive c (Nat.pow_le_pow_right two_pos h)
      (Nat.pow_le_pow_right two_pos (Nat.le_succ j₁)),
      show j₁ + 1 - j₀ = j₁ - j₀ + 1 by omega, Nat.add_mul, one_mul]
    exact Nat.add_le_add ih' blk

/-- A polynomial of degree two with positive leading coefficient is at least `t² / 2` from some
point on. -/
theorem sq_le_two_mul (c₀ c₁ κ : ℤ) (hκ : 1 ≤ κ) {t : ℕ}
    (ht : 2 * c₀.natAbs + 2 * c₁.natAbs + 1 ≤ t) :
    (t : ℤ) ^ 2 ≤ 2 * (c₀ + c₁ * t + κ * t ^ 2) := by
  have ht' : (2 : ℤ) * c₀.natAbs + 2 * c₁.natAbs + 1 ≤ t := by exact_mod_cast ht
  have a₀ : -(c₀.natAbs : ℤ) ≤ c₀ := by omega
  have a₁ : -(c₁.natAbs : ℤ) ≤ c₁ := by omega
  have t₀ : (0 : ℤ) ≤ t := Int.natCast_nonneg _
  have t₁ : (1 : ℤ) ≤ t := by omega
  have h₁ := mul_le_mul_of_nonneg_right a₁ t₀
  have h₂ := mul_le_mul_of_nonneg_right hκ (sq_nonneg (t : ℤ))
  have h₃ := mul_le_mul_of_nonneg_right ht' t₀
  have h₄ := mul_le_mul_of_nonneg_left t₁ (Int.natCast_nonneg c₀.natAbs)
  nlinarith

namespace Tiling
namespace HalfPlane
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

/-- **Too many small sides.** There is no family of paths of places, the path `t` of length `t`,
on which the sides go from `t² / 4` to `-t² / 4` in steps of at most `C (t + 1)`. -/
theorem false_of_path {M C : ℕ}
    (bound : ∀ n, {i | T.side i = n}.Finite ∧ {i | T.side i = n}.ncard ≤ M)
    (π : ℕ → ℕ → ℤ × ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (inj : ∀ t i t' i', i ≤ t → i' ≤ t' → π t i = π t' i' → t = t' ∧ i = i')
    (deep : ∀ t i, 0 ≤ H.depth (π t i).2) (t₀ : ℕ)
    (high : ∀ t : ℕ, t₀ ≤ t → (t : ℤ) ^ 2 ≤ 4 * (ε * H.val (π t 0).1 (π t 0).2))
    (low : ∀ t : ℕ, t₀ ≤ t → 4 * (ε * H.val (π t t).1 (π t t).2) ≤ -(t : ℤ) ^ 2)
    (steps : ∀ t i, i < t →
      (H.val (π t (i + 1)).1 (π t (i + 1)).2 - H.val (π t i).1 (π t i).2).natAbs ≤ C * (t + 1)) :
    False := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = C + 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = D + 1 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = t₀ + a + 3 * M * D + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = D * 4 ^ J := ⟨_, rfl⟩
  have four : 4 * D ≤ 4 ^ a := by
    have : D ≤ 4 ^ D := D.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by norm_num) D)
    rw [ha, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right 4 this
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℤ, g = fun t i => ε * H.val (π t i).1 (π t i).2 := ⟨_, rfl⟩
  -- one path
  have row : ∀ j t, J + a ≤ j → j < 2 * J → 2 ^ j ≤ t → t < 2 ^ (j + 1) → 2 ^ (2 * J - j) ≤
      ((Finset.range (t + 1)).filter fun i => -(N : ℤ) < g t i ∧ g t i ≤ N).card := by
    intro j t h₁ h₂ h₃ h₄
    have big : 4 * N ≤ t * t := by
      calc 4 * N = 4 * D * 4 ^ J := by rw [hN]; ring
        _ ≤ 4 ^ a * 4 ^ J := Nat.mul_le_mul_right _ four
        _ = 2 ^ (J + a) * 2 ^ (J + a) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
        _ ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h₁)
          (Nat.pow_le_pow_right two_pos h₁)
        _ ≤ t * t := Nat.mul_le_mul h₃ h₃
    have big' : (4 : ℤ) * N ≤ (t : ℤ) ^ 2 := by
      rw [sq]
      exact_mod_cast big
    have ht₀ : t₀ ≤ t := by
      have := J.lt_two_pow_self
      have := Nat.pow_le_pow_right (n := 2) two_pos (show J ≤ j by omega)
      omega
    have hi := high t ht₀
    have lo := low t ht₀
    refine le_card_between (g t) (δ := ((D * 2 ^ (j + 1) : ℕ) : ℤ)) (by rw [hD]; positivity)
      (fun i hi => ?_) ?_ ?_ ?_
    · have s := steps t i hi
      have s' : C * (t + 1) ≤ D * 2 ^ (j + 1) := Nat.mul_le_mul (by omega) (by omega)
      have s'' : ((H.val (π t (i + 1)).1 (π t (i + 1)).2 -
          H.val (π t i).1 (π t i).2).natAbs : ℤ) ≤ (D * 2 ^ (j + 1) : ℕ) := by
        exact_mod_cast s.trans s'
      rw [hg]
      rcases hε with rfl | rfl <;> dsimp only <;> omega
    · rw [hg]
      dsimp only
      omega
    · rw [hg]
      dsimp only
      omega
    · have e : 2 ^ (2 * J - j) * (D * 2 ^ (j + 1)) = 2 * N := by
        rw [hN, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
          show 2 * J = 2 * J - j + j by omega, show 2 * J - j + j - j = 2 * J - j by omega]
        ring
      have e' : ((2 ^ (2 * J - j) : ℕ) : ℤ) * ((D * 2 ^ (j + 1) : ℕ) : ℤ) = 2 * N := by
        exact_mod_cast e
      rw [e']
      ring_nf
      exact le_rfl
  have total := mul_le_sum_blocks
    (fun t => ((Finset.range (t + 1)).filter fun i => -(N : ℤ) < g t i ∧ g t i ≤ N).card)
    (J := J) (j₀ := J + a) (j₁ := 2 * J) (by omega) le_rfl row
  rw [← Finset.card_sigma] at total
  -- the places of all paths
  have injOn : Set.InjOn (fun z : (_ : ℕ) × ℕ => π z.1 z.2)
      ((Finset.Ico (2 ^ (J + a)) (2 ^ (2 * J))).sigma fun t =>
        (Finset.range (t + 1)).filter fun i => -(N : ℤ) < g t i ∧ g t i ≤ N : Finset _) := by
    rintro ⟨t, i⟩ hz ⟨t', i'⟩ hz' e
    have m : i < t + 1 := Finset.mem_range.1
      (Finset.mem_filter.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hz)).2).1
    have m' : i' < t' + 1 := Finset.mem_range.1
      (Finset.mem_filter.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hz')).2).1
    obtain ⟨rfl, rfl⟩ := inj t i t' i' (by omega) (by omega) e
    rfl
  have le := H.card_le_of_side_le bound (N := N)
    (((Finset.Ico (2 ^ (J + a)) (2 ^ (2 * J))).sigma fun t =>
      (Finset.range (t + 1)).filter fun i => -(N : ℤ) < g t i ∧ g t i ≤ N).image
        fun z : (_ : ℕ) × ℕ => π z.1 z.2)
    (fun p hp => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hp
      exact deep _ _)
    fun p hp => by
      obtain ⟨⟨t, i⟩, hz, rfl⟩ := Finset.mem_image.1 hp
      have m := (Finset.mem_filter.1 (Finset.mem_sigma.1 hz).2).2
      rw [hg] at m
      rw [← natAbs_a]
      show (H.val (π t i).1 (π t i).2).natAbs ≤ N
      rcases hε with rfl | rfl <;> dsimp only at m <;> omega
  rw [Finset.card_image_of_injOn injOn] at le
  have := total.trans le
  rw [hN, show 3 * M * (D * 4 ^ J) = 3 * M * D * 4 ^ J by ring] at this
  have := Nat.le_of_mul_le_mul_right this (by positivity)
  omega

variable {H} in
/-- **The third power of `1 + E + E²` does not kill the rows of a sector.** -/
theorem Kills.false_of_three {s d₁ M : ℕ} (hs : 2 ≤ s) (zero : H.Kills 3 s d₁)
    (bound : ∀ n, {i | T.side i = n}.Finite ∧ {i | T.side i = n}.ncard ≤ M) : False := by
  obtain ⟨β, cls⟩ := (zero.mono (Nat.le_add_right d₁ 2)).exists_class hs (Nat.le_add_left 2 d₁)
  obtain ⟨q, hq⟩ : ∃ q : ℤ × ℤ, q = (0, H.depth ((d₁ + 2 : ℕ) : ℤ)) := ⟨_, rfl⟩
  have dq : H.depth q.2 = (d₁ + 2 : ℕ) := by
    rw [hq]
    exact H.depth_depth _
  have wide : (2 : ℤ) * 2 ≤ s * ((d₁ + 2 : ℕ) : ℤ) :=
    mul_le_mul (by exact_mod_cast hs) (by push_cast; omega) (by norm_num) (Int.natCast_nonneg _)
  have top := cls.top hs (by omega) 2 le_rfl q dq.ge (by
    rw [dq, hq, abs_zero]
    push_cast at wide ⊢
    omega)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ → ℤ, u = fun P R => H.val (H.cone q P R).1 (H.cone q P R).2 :=
    ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℤ, τ = fun j : ℕ => β (q.1 + 2 * q.2 + j) := ⟨_, rfl⟩
  have top : Top 2 τ u := by
    refine top.congr (fun j => ?_) fun P R => ?_
    · rw [hτ, neg_sq, sq, H.up_mul_up, one_mul]
    · rw [hu]
      simp only [Nat.sub_self, Function.iterate_zero, id_eq]
  have sum : τ 0 + τ 1 + τ 2 = 0 := by
    have := cls.2.1 (q.1 + 2 * q.2)
    rw [hτ]
    push_cast
    rw [add_zero]
    linarith
  have val_eq : ∀ P R, H.val (H.cone q P R).1 (H.cone q P R).2 = u P R := fun P R => by rw [hu]
  have deep : ∀ P R, 0 ≤ H.depth (H.cone q P R).2 := fun P R => by
    have := H.depth_cone q P R
    omega
  have two := top.two_mul_eq
  have eP := Top.eq_one top.1
  have eR := Top.eq_one top.2
  simp only [nsmul_eq_mul, Nat.reduceAdd] at eP eR
  obtain ⟨A, hA⟩ : ∃ A, A = dP u 0 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = dR u 0 0 := ⟨_, rfl⟩
  rw [← hA] at eP two
  rw [← hB] at eR two
  by_cases flat : τ 0 = 0 ∧ τ 1 = 0 ∧ τ 2 = 0
  · -- no quadratic part
    obtain ⟨z₀, z₁, z₂⟩ := flat
    refine H.false_of_linear bound q (by rw [dq]; positivity)
      (C := (u 0 0).natAbs + A.natAbs + B.natAbs) fun n P R hP hR => ?_
    have e : u P R = u 0 0 + P * A + R * B := by
      have := two P R
      rw [z₀, z₁, z₂] at this
      linarith
    rw [val_eq, e]
    exact natAbs_affine_le _ _ _ hP hR
  -- the steps of the three kinds
  obtain ⟨C, hC⟩ : ∃ C, C = (A.natAbs + (τ 0).natAbs + (τ 1).natAbs) +
      (B.natAbs + (τ 1).natAbs + (τ 2).natAbs) := ⟨_, rfl⟩
  have stepP : ∀ t P R : ℕ, P ≤ t → R ≤ t →
      (dP u P R).natAbs ≤ (A.natAbs + (τ 0).natAbs + (τ 1).natAbs) * (t + 1) := by
    intro t P R hP hR
    rw [eP]
    exact natAbs_affine_le _ _ _ (by omega) (by omega)
  have stepR : ∀ t P R : ℕ, P ≤ t → R ≤ t →
      (dR u P R).natAbs ≤ (B.natAbs + (τ 1).natAbs + (τ 2).natAbs) * (t + 1) := by
    intro t P R hP hR
    rw [eR]
    exact natAbs_affine_le _ _ _ (by omega) (by omega)
  -- a path between two rays on which the quadratic part has different signs
  have key : ∀ (ρ : ℕ → ℕ → ℕ × ℕ) (c₀ c₁ κ c₀' c₁' κ' : ℤ),
      (∀ t i t' i', i ≤ t → i' ≤ t' → ρ t i = ρ t' i' → t = t' ∧ i = i') →
      (∀ t : ℕ, 2 * u (ρ t 0).1 (ρ t 0).2 = c₀ + c₁ * t + κ * t ^ 2) →
      (∀ t : ℕ, 2 * u (ρ t t).1 (ρ t t).2 = c₀' + c₁' * t + κ' * t ^ 2) →
      (∀ t i, i < t → (u (ρ t (i + 1)).1 (ρ t (i + 1)).2 - u (ρ t i).1 (ρ t i).2).natAbs ≤
        C * (t + 1)) → (0 < κ ∧ κ' < 0) ∨ (κ < 0 ∧ 0 < κ') → False := by
    intro ρ c₀ c₁ κ c₀' c₁' κ' inj h₀ h₁ st sign
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = 2 * c₀.natAbs + 2 * c₁.natAbs + 1 +
        (2 * c₀'.natAbs + 2 * c₁'.natAbs + 1) := ⟨_, rfl⟩
    have inj' : ∀ t i t' i', i ≤ t → i' ≤ t' →
        H.cone q (ρ t i).1 (ρ t i).2 = H.cone q (ρ t' i').1 (ρ t' i').2 → t = t' ∧ i = i' :=
      fun t i t' i' h h' e => inj t i t' i' h h'
        (Prod.ext (H.cone_injective q e).1 (H.cone_injective q e).2)
    have st' : ∀ t i, i < t → (H.val (H.cone q (ρ t (i + 1)).1 (ρ t (i + 1)).2).1
        (H.cone q (ρ t (i + 1)).1 (ρ t (i + 1)).2).2 - H.val (H.cone q (ρ t i).1 (ρ t i).2).1
          (H.cone q (ρ t i).1 (ρ t i).2).2).natAbs ≤ C * (t + 1) := fun t i hi => by
      rw [val_eq, val_eq]
      exact st t i hi
    rcases sign with ⟨s₁, s₂⟩ | ⟨s₁, s₂⟩
    · refine H.false_of_path bound (fun t i => H.cone q (ρ t i).1 (ρ t i).2) (Or.inl rfl) inj'
        (fun t i => deep _ _) t₀ (fun t ht => ?_) (fun t ht => ?_) st'
      · have := sq_le_two_mul c₀ c₁ κ (by omega) (t := t) (by omega)
        rw [val_eq, one_mul]
        linarith [h₀ t]
      · have := sq_le_two_mul (-c₀') (-c₁') (-κ') (by omega) (t := t)
          (by rw [Int.natAbs_neg, Int.natAbs_neg]; omega)
        rw [val_eq, one_mul]
        linarith [h₁ t]
    · refine H.false_of_path bound (fun t i => H.cone q (ρ t i).1 (ρ t i).2) (Or.inr rfl) inj'
        (fun t i => deep _ _) t₀ (fun t ht => ?_) (fun t ht => ?_) st'
      · have := sq_le_two_mul (-c₀) (-c₁) (-κ) (by omega) (t := t)
          (by rw [Int.natAbs_neg, Int.natAbs_neg]; omega)
        rw [val_eq]
        linarith [h₀ t]
      · have := sq_le_two_mul c₀' c₁' κ' (by omega) (t := t) (by omega)
        rw [val_eq]
        linarith [h₁ t]
  have e₁₀ : ∀ t : ℕ, 2 * u t 0 = 2 * u 0 0 + (2 * A - τ 0) * t + τ 0 * t ^ 2 := fun t => by
    have := two t 0
    push_cast at this
    linarith
  have e₁₁ : ∀ t : ℕ, 2 * u t t =
      2 * u 0 0 + (2 * A - τ 0 + (2 * B - τ 2)) * t + τ 1 * t ^ 2 := fun t => by
    have := two t t
    have s : (τ 0 + τ 1 + τ 2) * (t : ℤ) ^ 2 = 0 := by rw [sum, zero_mul]
    linarith
  have e₀₁ : ∀ t : ℕ, 2 * u 0 t = 2 * u 0 0 + (2 * B - τ 2) * t + τ 2 * t ^ 2 := fun t => by
    have := two 0 t
    push_cast at this
    linarith
  have signs : (0 < τ 0 ∧ τ 1 < 0 ∨ τ 0 < 0 ∧ 0 < τ 1) ∨ (0 < τ 0 ∧ τ 2 < 0 ∨ τ 0 < 0 ∧ 0 < τ 2) ∨
      (0 < τ 1 ∧ τ 2 < 0 ∨ τ 1 < 0 ∧ 0 < τ 2) := by omega
  rcases signs with sign | sign | sign
  · -- from the ray `(1, 0)` to the ray `(1, 1)`
    refine key (fun t i => (t, i)) _ _ _ _ _ _ (fun t i t' i' _ _ e => ?_) e₁₀ e₁₁
      (fun t i hi => ?_) sign
    · exact ⟨(Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2⟩
    · exact (stepR t t i le_rfl hi.le).trans (Nat.mul_le_mul_right _ (by omega))
  · -- from the ray `(1, 0)` to the ray `(0, 1)`
    refine key (fun t i => (t - i, i)) _ _ _ _ _ _ (fun t i t' i' h h' e => ?_)
      (fun t => e₁₀ t) (fun t => by rw [Nat.sub_self]; exact e₀₁ t) (fun t i hi => ?_) sign
    · have e₁ := (Prod.ext_iff.1 e).1
      have e₂ := (Prod.ext_iff.1 e).2
      dsimp only at e₁ e₂
      omega
    · have e : u (t - (i + 1)) (i + 1) - u (t - i) i =
          dR u (t - (i + 1)) i - dP u (t - (i + 1)) i := by
        simp only [dP, dR, show t - (i + 1) + 1 = t - i by omega]
        ring
      dsimp only
      rw [e, hC, Nat.add_mul]
      exact (Int.natAbs_sub_le _ _).trans (Nat.add_comm _ _ ▸ Nat.add_le_add
        (stepP t _ i (by omega) hi.le) (stepR t _ i (by omega) hi.le))
  · -- from the ray `(1, 1)` to the ray `(0, 1)`
    refine key (fun t i => (t - i, t)) _ _ _ _ _ _ (fun t i t' i' h h' e => ?_)
      (fun t => e₁₁ t) (fun t => by rw [Nat.sub_self]; exact e₀₁ t) (fun t i hi => ?_) sign
    · have e₁ := (Prod.ext_iff.1 e).1
      have e₂ := (Prod.ext_iff.1 e).2
      dsimp only at e₁ e₂
      omega
    · have e : u (t - (i + 1)) t - u (t - i) t = -dP u (t - (i + 1)) t := by
        simp only [dP, show t - (i + 1) + 1 = t - i by omega]
        ring
      dsimp only
      rw [e, Int.natAbs_neg]
      exact (stepP t _ t (by omega) le_rfl).trans (Nat.mul_le_mul_right _ (by omega))

end HalfPlane
end Tiling
end Repeats
