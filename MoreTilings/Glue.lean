module

public import MoreTilings.Labels
public import SquareTilings.Tools
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# From filled blocks to a tiling

A plan consists of blocks: level `j` has the finitely many blocks `κ j`, squares of side
`2 ^ j` at integer positions on boards. `build` scales a plan by a large factor `c` and
fills all blocks by squares, where side `n` is used exactly `f n` times.
-/

@[expose] public section

namespace MoreTilings
open Finset SquareTilings

/-- The square of side `n` at `(x, y)` contains the unit cell `(u, v)`. -/
def Contains (x y : ℤ) (n : ℕ) (u v : ℤ) : Prop := (x ≤ u ∧ u < x + n) ∧ (y ≤ v ∧ v < y + n)

/-- The square number `(n, i)`: copy `i` of side `n`, where `f n` copies exist. -/
def IsCopy (f : ℕ → ℕ∞) (q : ℕ × ℕ) : Prop := 1 ≤ q.1 ∧ (q.2 : ℕ∞) < f q.1

/-- The elements of a countable set can be numbered by the `i` below its cardinality. -/
theorem exists_numbering {P : Type} [Countable P] [Nonempty P] (A : Set P) :
    ∃ g : ℕ → P, Set.BijOn g {i | (i : ℕ∞) < A.encard} A := by
  classical
  by_cases hA : A.Finite
  · have : Finite A := hA
    have hn : A.encard = (Nat.card A : ℕ∞) := hA.cast_ncard_eq.symm
    let e := Finite.equivFin A
    let g (i : ℕ) : P := if h : i < Nat.card A then (e.symm ⟨i, h⟩).val else Classical.arbitrary P
    have hg (i : ℕ) (h : i < Nat.card A) : g i = (e.symm ⟨i, h⟩).val := dite_eq_left h
    have lt {i : ℕ} (hi : i ∈ {i : ℕ | (i : ℕ∞) < A.encard}) : i < Nat.card A := by
      rw [Set.mem_ofPred_eq, hn] at hi
      exact_mod_cast hi
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i hi
      rw [hg i (lt hi)]
      exact (e.symm _).property
    · intro i hi j hj hij
      rw [hg i (lt hi), hg j (lt hj)] at hij
      exact congrArg Fin.val (e.symm.injective (Subtype.ext hij))
    · intro a ha
      refine ⟨(e ⟨a, ha⟩).val, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, hn]
        exact_mod_cast (e ⟨a, ha⟩).isLt
      · rw [hg _ (e ⟨a, ha⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
  · have : Infinite A := Set.infinite_coe_iff.mpr hA
    obtain ⟨e⟩ : Nonempty (ℕ ≃ A) := nonempty_equiv_of_countable
    refine ⟨fun i => (e i).val, fun i _ => (e i).property,
      fun i _ j _ hij => e.injective (Subtype.ext hij), fun a ha => ⟨e.symm ⟨a, ha⟩, ?_, by simp⟩⟩
    rw [Set.mem_ofPred_eq, Set.encard_eq_top_iff.mpr hA]
    exact ENat.natCast_lt_top _

/-- Disjoint blocks at `(X p, Y p)` on boards `b p`, each tiled by the sides in `S p`. If
side `n` occurs in `f n` blocks, the copies `(n, i)` tile the union of the blocks. -/
theorem glue_blocks {P β : Type} [Countable P] [Nonempty P] {S : P → Finset ℕ} {w h : P → ℕ}
    {f : ℕ → ℕ∞} (X Y : P → ℤ) (b : P → β) (hS : ∀ p, TilesRect (w p) (h p) (S p))
    (hf : ∀ n, 1 ≤ n → {p | n ∈ S p}.encard = f n) :
    let In (p : P) (u v : ℤ) : Prop := (X p ≤ u ∧ u < X p + w p) ∧ (Y p ≤ v ∧ v < Y p + h p)
    (∀ p p' u v, b p = b p' → In p u v → In p' u v → p = p') →
    ∃ (k : ℕ × ℕ → β) (x y : ℕ × ℕ → ℤ), ∀ c u v,
      ((∃ p, b p = c ∧ In p u v) → ∃! q, IsCopy f q ∧ k q = c ∧ Contains (x q) (y q) q.1 u v) ∧
      ∀ q, IsCopy f q → k q = c → Contains (x q) (y q) q.1 u v → ∃ p, b p = c ∧ In p u v := by
  intro In hdisj
  choose x₀ y₀ hb hc using hS
  choose g hg using fun n => exists_numbering {p | n ∈ S p}
  have mem (q : ℕ × ℕ) (hq : IsCopy f q) : q.1 ∈ S (g q.1 q.2) :=
    (hg q.1).1 (by rw [Set.mem_ofPred_eq, hf q.1 hq.1]; exact hq.2)
  -- a copy that contains a cell lies in a block that contains the cell
  have sub (q : ℕ × ℕ) (hq : IsCopy f q) (u v : ℤ)
      (h : Contains (X (g q.1 q.2) + x₀ (g q.1 q.2) q.1) (Y (g q.1 q.2) + y₀ (g q.1 q.2) q.1)
        q.1 u v) : In (g q.1 q.2) u v := by
    have := hb _ _ (mem q hq)
    unfold Contains at h
    simp only [In]
    omega
  refine ⟨fun q => b (g q.1 q.2), fun q => X (g q.1 q.2) + x₀ (g q.1 q.2) q.1,
    fun q => Y (g q.1 q.2) + y₀ (g q.1 q.2) q.1, fun c u v => ⟨?_, ?_⟩⟩
  · rintro ⟨p, rfl, hp⟩
    have hp' := hp
    simp only [In] at hp'
    obtain ⟨n, ⟨hn, hcov⟩, huniq⟩ := hc p (u - X p).toNat (v - Y p).toNat (by omega) (by omega)
    have hn1 := (hb p n hn).1
    obtain ⟨i, hi, hgi⟩ := (hg n).2.2 (show p ∈ {p | n ∈ S p} from hn)
    rw [Set.mem_ofPred_eq, hf n hn1] at hi
    refine ⟨(n, i), ⟨⟨hn1, hi⟩, by simp only [hgi], ?_⟩, ?_⟩
    · simp only [hgi]
      unfold Covers at hcov
      unfold Contains
      omega
    · rintro ⟨n', i'⟩ ⟨hq, hk, hcov'⟩
      have hpp : g n' i' = p := hdisj _ _ u v hk (sub _ hq u v hcov') hp
      have hm := mem _ hq
      simp only [hpp] at hcov' hm
      obtain rfl : n' = n := huniq n' ⟨hm, by
        unfold Contains at hcov'
        unfold Covers
        omega⟩
      have : i' = i := (hg n').2.1 (by rw [Set.mem_ofPred_eq, hf n' hn1]; exact hq.2)
        (by rw [Set.mem_ofPred_eq, hf n' hn1]; exact hi) (hpp.trans hgi.symm)
      rw [this]
  · intro q hq hk h
    exact ⟨_, hk, sub q hq u v h⟩

theorem scaled_iff {c : ℕ} (hc : 1 ≤ c) (X u : ℤ) (l : ℕ) :
    ((c : ℤ) * X ≤ u ∧ u < c * X + (l * c : ℕ)) ↔ (X ≤ u / c ∧ u / c < X + l) := by
  have h0 : (0 : ℤ) < c := by exact_mod_cast hc
  rw [Int.le_ediv_iff_mul_le h0, Int.ediv_lt_iff_lt_mul h0]
  push_cast
  rw [mul_comm X, add_mul, mul_comm X]

/-- **Filling a plan.** The blocks of level `j` are squares of side `2 ^ j` at `(X p, Y p)`
on the board `b p`, disjoint, and at most `K (j + 1)` in number. The sizes `n` with
`f n = 0` are few. Then, for every large `c`, the union of the blocks scaled by `c` is tiled
by the copies `(n, i)`, `i < f n`. -/
theorem build (K : ℕ) (f : ℕ → ℕ∞) (N₁ : ℕ)
    (hf : ∀ N ≥ N₁, (((Icc 1 N).filter (f · = 0)).card : ℝ) ≤ N / Real.log N ^ 14) :
    ∃ C : ℕ, ∀ c ≥ C, ∀ {β : Type} (κ : ℕ → Type) [∀ j, Fintype (κ j)]
      (X Y : (Σ j, κ j) → ℤ) (b : (Σ j, κ j) → β) (j₀ : ℕ),
      (∀ j, Fintype.card (κ j) ≤ K * (j + 1)) → (∀ j ≥ j₀, Nonempty (κ j)) →
      (∀ p p' u v, b p = b p' → Contains (X p) (Y p) (2 ^ p.1) u v →
        Contains (X p') (Y p') (2 ^ p'.1) u v → p = p') →
      ∃ (k : ℕ × ℕ → β) (x y : ℕ × ℕ → ℤ), ∀ d u v,
        ((∃ p, b p = d ∧ Contains (X p) (Y p) (2 ^ p.1) (u / c) (v / c)) →
          ∃! q, IsCopy f q ∧ k q = d ∧ Contains (x q) (y q) q.1 u v) ∧
        ∀ q, IsCopy f q → k q = d → Contains (x q) (y q) q.1 u v →
          ∃ p, b p = d ∧ Contains (X p) (Y p) (2 ^ p.1) (u / c) (v / c) := by
  obtain ⟨N₀, D, hD, H⟩ := levels
  obtain ⟨N₂, hN₂⟩ := room_of_zeros hD (9 * K * D)
  refine ⟨N₂ + N₀ + N₁ + 1, ?_⟩
  intro c hc β κ _ X Y b j₀ hcard hne hdisj
  have hc1 : 1 ≤ c := by omega
  let N (j : ℕ) : ℕ := 2 ^ j * c
  have hcN (j : ℕ) : c ≤ N j := Nat.le_mul_of_pos_left _ (by positivity)
  have hjN (j : ℕ) : j ≤ N j := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hc1)
  have hmono {i j : ℕ} (hij : i ≤ j) : N i ≤ N j :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hij)
  have hroom (j : ℕ) : (((Icc 1 (N j)).filter (f · = 0)).card : ℝ) +
      ∑ l ∈ range (j + 1), Fintype.card (κ l) * cost D (N l) ≤ room D (N j) := by
    have hcj := hcN j
    have hN1 : 1 ≤ N j := hc1.trans hcj
    obtain ⟨hL, h1⟩ := hN₂ (N j) (by omega)
    have h2 := hf (N j) (by omega)
    set L := Real.log (N j : ℝ) with hLdef
    have hj : (j : ℝ) + 1 ≤ 3 * L := by
      have h3 : (2 : ℝ) ^ j ≤ N j := by
        exact_mod_cast (Nat.le_mul_of_pos_right (2 ^ j) hc1 : 2 ^ j ≤ 2 ^ j * c)
      have h4 := Real.log_le_log (by positivity) h3
      rw [Real.log_pow] at h4
      have h5 : (j : ℝ) * (1 / 2) ≤ j * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg j)
      linarith
    have h3 : ∀ l ∈ range (j + 1),
        (Fintype.card (κ l) : ℝ) * cost D (N l) ≤ K * (j + 1) * (D * L ^ 8) := by
      intro l hl
      have hl : l ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hl)
      have h4 : (Fintype.card (κ l) : ℝ) ≤ K * (j + 1) := by
        exact_mod_cast (hcard l).trans (Nat.mul_le_mul_left _ (by omega))
      have h5 : Real.log (N l : ℝ) ≤ L := Real.log_le_log
        (by exact_mod_cast hc1.trans (hcN l)) (by exact_mod_cast hmono hl)
      have h6 : 0 ≤ Real.log (N l : ℝ) := Real.log_natCast_nonneg _
      unfold cost
      gcongr
    have h6 := sum_le_sum h3
    rw [sum_const, card_range, nsmul_eq_mul] at h6
    push_cast at h6
    have h7 : ((j : ℝ) + 1) * (K * (j + 1) * (D * L ^ 8)) ≤ 9 * K * D * L ^ 10 := by
      calc _ = K * D * L ^ 8 * ((j : ℝ) + 1) ^ 2 := by ring
        _ ≤ K * D * L ^ 8 * (3 * L) ^ 2 := by gcongr
        _ = _ := by ring
    linarith
  obtain ⟨S, h1, h2, h3⟩ := H κ N (fun j _ => N j) (fun j _ => N j) f j₀
    (fun j => by have := hcN j; omega) hne (fun n => ⟨n, fun j hj => hj.trans (hjN j)⟩)
    (fun j _ => ⟨le_rfl, by omega, le_rfl, by omega⟩) hroom
  have scale (p : Σ j, κ j) (u v : ℤ) :
      ((c * X p ≤ u ∧ u < c * X p + (N p.1 : ℕ)) ∧ (c * Y p ≤ v ∧ v < c * Y p + (N p.1 : ℕ))) ↔
        Contains (X p) (Y p) (2 ^ p.1) (u / c) (v / c) :=
    and_congr (scaled_iff hc1 _ _ _) (scaled_iff hc1 _ _ _)
  have : Nonempty (Σ j, κ j) := ⟨⟨j₀, (hne j₀ le_rfl).some⟩⟩
  have hf' (n : ℕ) (hn : 1 ≤ n) : {p : Σ j, κ j | n ∈ S p.1 p.2}.encard = f n := by
    rw [← h3 n hn, ← Set.InjOn.encard_image (f := Sigma.fst) (s := {p | n ∈ S p.1 p.2})]
    · congr 1
      ext j
      simp
    · rintro ⟨j, i⟩ hi ⟨j', i'⟩ hi' (rfl : j = j')
      rw [h2 j i i' n hi hi']
  obtain ⟨k, x, y, h⟩ := glue_blocks (S := fun p : Σ j, κ j => S p.1 p.2)
    (w := fun p => N p.1) (h := fun p => N p.1) (fun p => c * X p) (fun p => c * Y p) b
    (fun p => h1 p.1 p.2) hf' (fun p p' u v hb hp hp' =>
      hdisj p p' _ _ hb ((scale p u v).1 hp) ((scale p' u v).1 hp'))
  refine ⟨k, x, y, fun d u v => ?_⟩
  simpa only [scale] using h d u v

end MoreTilings
