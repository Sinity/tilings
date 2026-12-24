module

public import MoreTilings.Glue
import Mathlib.Tactic

/-!
# Countably many quarter-planes with prescribed multiplicities

A quarter-plane without the square `[0, 2^t)²` at its corner consists of three squares of
side `2^j` for every `j ≥ t`. With this plan `build` tiles countably many quarter-planes
at once: quarter-plane `d` starts with a square of side `2^d` at its corner.
-/

@[expose] public section

namespace MoreTilings
open Finset SquareTilings

/-- The three squares of side `2^j` that double a board of side `2^j` lie at
`2^j (dx e, dy e)`. -/
def dx : Fin 3 → ℕ := ![1, 0, 1]
@[inherit_doc dx] def dy : Fin 3 → ℕ := ![0, 1, 1]

/-- The cell `(u, v)` lies in square `e` of level `j`. -/
def InRing (j : ℕ) (e : Fin 3) (u v : ℤ) : Prop :=
  Contains ((2 ^ j * dx e : ℕ) : ℤ) ((2 ^ j * dy e : ℕ) : ℤ) (2 ^ j) u v

theorem inRing_iff (j : ℕ) (e : Fin 3) (u v : ℤ) : InRing j e u v ↔
    (e = 0 ∧ ((2 ^ j ≤ u ∧ u < 2 ^ (j + 1)) ∧ 0 ≤ v ∧ v < 2 ^ j)) ∨
    (e = 1 ∧ ((0 ≤ u ∧ u < 2 ^ j) ∧ 2 ^ j ≤ v ∧ v < 2 ^ (j + 1))) ∨
    (e = 2 ∧ ((2 ^ j ≤ u ∧ u < 2 ^ (j + 1)) ∧ 2 ^ j ≤ v ∧ v < 2 ^ (j + 1))) := by
  unfold InRing Contains
  rw [pow_succ]
  push_cast
  generalize (2 : ℤ) ^ j = a
  fin_cases e <;> simp [dx, dy] <;> omega

/-- A cell in a square of level `j` has nonnegative coordinates, the larger of them between
`2^j` and `2^(j+1)`. -/
theorem InRing.bounds {j : ℕ} {e : Fin 3} {u v : ℤ} (h : InRing j e u v) :
    0 ≤ u ∧ 0 ≤ v ∧ 2 ^ j ≤ max u v ∧ max u v < 2 ^ (j + 1) := by
  have h0 : (0 : ℤ) < 2 ^ j := by positivity
  rw [inRing_iff, pow_succ] at h
  rw [pow_succ]
  omega

theorem InRing.unique {j j' : ℕ} {e e' : Fin 3} {u v : ℤ} (h : InRing j e u v)
    (h' : InRing j' e' u v) : j = j' ∧ e = e' := by
  have key {i i' : ℕ} (h1 : (2 : ℤ) ^ i ≤ max u v) (h2 : max u v < 2 ^ (i' + 1)) : i ≤ i' := by
    have : (2 : ℤ) ^ i < 2 ^ (i' + 1) := h1.trans_lt h2
    exact Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (by norm_num)).mp this)
  obtain rfl : j = j' :=
    le_antisymm (key h.bounds.2.2.1 h'.bounds.2.2.2) (key h'.bounds.2.2.1 h.bounds.2.2.2)
  refine ⟨rfl, ?_⟩
  rw [inRing_iff] at h h'
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> first | rfl | (exfalso; omega)

/-- A quarter-plane without the corner `[0, 2^t)²` is covered by the squares of the levels
from `t` on. -/
theorem exists_inRing (t : ℕ) {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ¬ (u < 2 ^ t ∧ v < 2 ^ t)) : ∃ j ≥ t, ∃ e, InRing j e u v := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hu.trans (le_max_left u v))
  have hm' : (2 : ℤ) ^ t ≤ max u v := by omega
  have hmt : 2 ^ t ≤ m := by rw [hm] at hm'; exact_mod_cast hm'
  have hm0 : m ≠ 0 := by have : 0 < 2 ^ t := by positivity
                         omega
  have h1 : (2 : ℤ) ^ Nat.log 2 m ≤ max u v := by
    rw [hm]; exact_mod_cast Nat.pow_log_le_self 2 hm0
  have h2 : max u v < 2 ^ (Nat.log 2 m + 1) := by
    rw [hm]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
  refine ⟨Nat.log 2 m, Nat.le_log_of_pow_le (by norm_num) hmt, ?_⟩
  simp only [inRing_iff]
  by_cases hu' : (2 : ℤ) ^ Nat.log 2 m ≤ u <;> by_cases hv' : (2 : ℤ) ^ Nat.log 2 m ≤ v
  · exact ⟨2, by simp; omega⟩
  · exact ⟨0, by simp; omega⟩
  · exact ⟨1, by simp; omega⟩
  · omega

/-- Quarter-planes indexed by `β` are tiled at once by squares, exactly `f n` of them with
side `n`. Quarter-plane `d` is opened at level `o d` by a square of side `2 ^ o d` at its
corner, and at most `K (j + 1)` of them are open at level `j`. -/
theorem quadrants_multiplicity {β : Type} [Nonempty β] (o : β → ℕ)
    [∀ j, Fintype {d // o d ≤ j}] (K : ℕ)
    (hK : ∀ j, Fintype.card {d // o d ≤ j} ≤ K * (j + 1)) (f : ℕ → ℕ∞)
    (hf : ∃ N₁, ∀ N ≥ N₁,
      (((Icc 1 N).filter (f · = 0)).card : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) / 2) :
    ∃ (k : ℕ × ℕ → β) (x y : ℕ × ℕ → ℕ), ∀ d u v,
      ∃! q, IsCopy f q ∧ k q = d ∧ Covers (x q) (y q) q.1 u v := by
  classical
  obtain ⟨N₁, hf⟩ := hf
  obtain ⟨C, hC⟩ := build (4 * K) f N₁ hf
  let emb (j : ℕ) (d : {d // o d = j}) : {d // o d ≤ j} := ⟨d.val, d.property.le⟩
  have emb_inj (j : ℕ) : Function.Injective (emb j) := fun d d' h =>
    Subtype.ext (congrArg (fun e => e.val) h)
  let _ (j : ℕ) : Fintype {d // o d = j} := Fintype.ofInjective _ (emb_inj j)
  let κ (j : ℕ) : Type := ({d // o d ≤ j} × Fin 3) ⊕ {d // o d = j}
  let X (p : Σ j, κ j) : ℤ := Sum.elim (fun i => ((2 ^ p.1 * dx i.2 : ℕ) : ℤ)) (fun _ => 0) p.2
  let Y (p : Σ j, κ j) : ℤ := Sum.elim (fun i => ((2 ^ p.1 * dy i.2 : ℕ) : ℤ)) (fun _ => 0) p.2
  let b (p : Σ j, κ j) : β := Sum.elim (fun i => i.1.val) (fun d => d.val) p.2
  have corner (j : ℕ) (u v : ℤ) : Contains 0 0 (2 ^ j) u v ↔
      (0 ≤ u ∧ u < 2 ^ j) ∧ 0 ≤ v ∧ v < 2 ^ j := by
    unfold Contains; push_cast; simp only [zero_add]
  have mono {i j : ℕ} (h : i ≤ j) : (2 : ℤ) ^ i ≤ 2 ^ j :=
    pow_le_pow_right₀ (by norm_num) h
  obtain ⟨d₀⟩ := ‹Nonempty β›
  obtain ⟨k, x, y, h⟩ := hC (C + 1) (by omega) κ X Y b (o d₀)
    (fun j => by
      have h1 := Fintype.card_le_of_injective _ (emb_inj j)
      have h2 := hK j
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_assoc]
      omega)
    (fun j hj => ⟨Sum.inl (⟨d₀, hj⟩, 0)⟩) (by
      rintro ⟨j, ⟨⟨d, hd⟩, e⟩ | ⟨d, hd⟩⟩ ⟨j', ⟨⟨d', hd'⟩, e'⟩ | ⟨d', hd'⟩⟩ u v hb hp hp' <;>
        obtain rfl : d = d' := hb
      · obtain ⟨rfl, rfl⟩ := (show InRing j e u v from hp).unique hp'
        rfl
      · have h1 := InRing.bounds (show InRing j e u v from hp)
        have h2 := (corner j' u v).1 hp'
        have := mono (i := j') (j := j) (by omega)
        omega
      · have h1 := InRing.bounds (show InRing j' e' u v from hp')
        have h2 := (corner j u v).1 hp
        have := mono (i := j) (j := j') (by omega)
        omega
      · obtain rfl : j = j' := hd.symm.trans hd'
        rfl)
  have hc0 : (0 : ℤ) < ((C + 1 : ℕ) : ℤ) := by positivity
  -- the squares lie in the quarter-planes
  have pos (q : ℕ × ℕ) (hq : IsCopy f q) : 0 ≤ x q ∧ 0 ≤ y q := by
    have hq1 := hq.1
    obtain ⟨⟨j, ⟨d, e⟩ | d⟩, -, hp⟩ :=
      (h (k q) (x q) (y q)).2 q hq rfl (by unfold Contains; omega)
    · have h1 := InRing.bounds (show InRing j e _ _ from hp)
      exact ⟨(Int.ediv_nonneg_iff_of_pos hc0).1 h1.1, (Int.ediv_nonneg_iff_of_pos hc0).1 h1.2.1⟩
    · have h1 := (corner j _ _).1 hp
      exact ⟨(Int.ediv_nonneg_iff_of_pos hc0).1 h1.1.1, (Int.ediv_nonneg_iff_of_pos hc0).1 h1.2.1⟩
  refine ⟨k, fun q => (x q).toNat, fun q => (y q).toNat, fun d u v => ?_⟩
  have hu : (0 : ℤ) ≤ (u : ℤ) / ((C + 1 : ℕ) : ℤ) := Int.ediv_nonneg (by simp) hc0.le
  have hv : (0 : ℤ) ≤ (v : ℤ) / ((C + 1 : ℕ) : ℤ) := Int.ediv_nonneg (by simp) hc0.le
  have ex : ∃ p, b p = d ∧ Contains (X p) (Y p) (2 ^ p.1)
      ((u : ℤ) / ((C + 1 : ℕ) : ℤ)) ((v : ℤ) / ((C + 1 : ℕ) : ℤ)) := by
    by_cases hd : (u : ℤ) / ((C + 1 : ℕ) : ℤ) < 2 ^ o d ∧ (v : ℤ) / ((C + 1 : ℕ) : ℤ) < 2 ^ o d
    · exact ⟨⟨o d, Sum.inr ⟨d, rfl⟩⟩, rfl, (corner _ _ _).2 ⟨⟨hu, hd.1⟩, hv, hd.2⟩⟩
    · obtain ⟨j, hj, e, he⟩ := exists_inRing (o d) hu hv hd
      exact ⟨⟨j, Sum.inl (⟨d, hj⟩, e)⟩, rfl, he⟩
  obtain ⟨q, ⟨hq, hk, hc⟩, hu⟩ := (h d u v).1 ex
  have conv (q : ℕ × ℕ) (hq : IsCopy f q) :
      Covers (x q).toNat (y q).toNat q.1 u v ↔ Contains (x q) (y q) q.1 u v := by
    have := pos q hq
    unfold Covers Contains
    omega
  exact ⟨q, ⟨hq, hk, (conv q hq).2 hc⟩, fun q' ⟨h1, h2, h3⟩ => hu q' ⟨h1, h2, (conv q' h1).1 h3⟩⟩

/-- **Theorem M for quarter-planes.** If few `n` have `f n = 0`, then countably many
quarter-planes can be tiled at once by squares, exactly `f n` of them with side `n`. -/
theorem quarter_planes_multiplicity (f : ℕ → ℕ∞)
    (hf : ∃ N₁, ∀ N ≥ N₁,
      (((Icc 1 N).filter (f · = 0)).card : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) / 2) :
    ∃ (k : ℕ × ℕ → ℕ) (x y : ℕ × ℕ → ℕ), ∀ d u v,
      ∃! q, IsCopy f q ∧ k q = d ∧ Covers (x q) (y q) q.1 u v := by
  let _ (j : ℕ) : Fintype {d : ℕ // id d ≤ j} :=
    Fintype.ofEquiv (Fin (j + 1)) ⟨fun i => ⟨i.val, Nat.lt_succ_iff.mp i.isLt⟩,
      fun d => ⟨d.val, Nat.lt_succ_iff.mpr d.property⟩, fun _ => rfl, fun _ => rfl⟩
  exact quadrants_multiplicity id 1 (fun j => by
    rw [Fintype.ofEquiv_card, Fintype.card_fin, one_mul]) f hf

/-- The same for `r ≥ 1` quarter-planes. -/
theorem finite_quarter_planes_multiplicity (r : ℕ) (hr : 1 ≤ r) (f : ℕ → ℕ∞)
    (hf : ∃ N₁, ∀ N ≥ N₁,
      (((Icc 1 N).filter (f · = 0)).card : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) / 2) :
    ∃ (k : ℕ × ℕ → Fin r) (x y : ℕ × ℕ → ℕ), ∀ d u v,
      ∃! q, IsCopy f q ∧ k q = d ∧ Covers (x q) (y q) q.1 u v := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact quadrants_multiplicity (fun _ => 0) r (fun j =>
    (Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_right r (Nat.succ_pos j))) f hf

end MoreTilings
