module

public import MoreTilings.Glue
import Mathlib.Tactic

/-!
# The plane with prescribed multiplicities

The board `[-o, o)²` is surrounded by four rectangles `N × (2o + N)` in a ring. The width
`N` can be chosen freely among the large numbers up to which `f` has few zeros, so it is
enough that there are infinitely many of them.
-/

@[expose] public section

namespace MoreTilings
open Finset SquareTilings

/-- Any fixed number of squares used before is small compared to a large `N`. -/
theorem exists_room (A : ℝ) : ∃ N₂ : ℕ, ∀ N ≥ N₂,
    A + 4 * cost N ≤ (N : ℝ) ^ ((97 : ℝ) / 100) / 2 := by
  let a : ℕ := 2 * (⌈A⌉₊ + 260)
  refine ⟨a ^ 2, fun N hN => ?_⟩
  have ha : 1 ≤ a := by simp only [a]; omega
  have hN1 : 1 ≤ N := (Nat.one_le_pow _ _ ha).trans hN
  have h1 := budget (a := a) hN1 (by
    calc
      a ^ 25 ≤ a ^ (2 * 24) := Nat.pow_le_pow_right ha (by norm_num)
      _ = (a ^ 2) ^ 24 := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left hN _)
  have h2 := one_le_root hN1
  have h3 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
  have h4 : (⌈A⌉₊ : ℝ) ≤ ⌈A⌉₊ * (N : ℝ) ^ ((1 : ℝ) / 100) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) h2
  simp only [a] at h1
  push_cast at h1
  unfold cost
  linarith

/-- Lower left corners and sides of the four rectangles around `[-o, o)²`: top, right,
bottom, left. -/
def ringX (o N : ℕ) : Fin 4 → ℤ := ![-(o + N : ℕ), o, -o, -(o + N : ℕ)]
@[inherit_doc ringX] def ringY (o N : ℕ) : Fin 4 → ℤ := ![o, -o, -(o + N : ℕ), -(o + N : ℕ)]
@[inherit_doc ringX] def ringW (o N : ℕ) : Fin 4 → ℕ := ![2 * o + N, N, 2 * o + N, N]
@[inherit_doc ringX] def ringH (o N : ℕ) : Fin 4 → ℕ := ![N, 2 * o + N, N, 2 * o + N]

/-- The cell `(u, v)` lies in rectangle `i` of the ring. -/
def InFrame (o N : ℕ) (i : Fin 4) (u v : ℤ) : Prop :=
  (ringX o N i ≤ u ∧ u < ringX o N i + ringW o N i) ∧
    (ringY o N i ≤ v ∧ v < ringY o N i + ringH o N i)

/-- The cell `(u, v)` lies in `[-o, o)²`. -/
def InBoard (o : ℕ) (u v : ℤ) : Prop := (-(o : ℤ) ≤ u ∧ u < o) ∧ (-(o : ℤ) ≤ v ∧ v < o)

theorem inFrame_iff (o N : ℕ) (u v : ℤ) :
    (∃ i, InFrame o N i u v) ↔ InBoard (o + N) u v ∧ ¬ InBoard o u v := by
  simp only [InFrame, Fin.exists_fin_succ, InBoard, ringX, ringY, ringW, ringH]
  simp
  omega

theorem InFrame.unique {o N : ℕ} {i i' : Fin 4} {u v : ℤ} (h : InFrame o N i u v)
    (h' : InFrame o N i' u v) : i = i' := by
  unfold InFrame at h h'
  fin_cases i <;> fin_cases i' <;> first
    | rfl
    | (exfalso; simp [ringX, ringY, ringW, ringH] at h h'; omega)

/-- **Theorem M for the plane.** If for infinitely many `N` few `n ≤ N` have `f n = 0`, then
the plane can be tiled by squares, exactly `f n` of them with side `n`. -/
theorem plane_multiplicity (f : ℕ → ℕ∞)
    (hf : ∀ N₁, ∃ N ≥ N₁,
      (((Icc 1 N).filter (f · = 0)).card : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) / 2) :
    ∃ x y : ℕ × ℕ → ℤ, ∀ u v, ∃! q, IsCopy f q ∧ Contains (x q) (y q) q.1 u v := by
  obtain ⟨N₀, H⟩ := levels
  have pick (j : ℕ) (s : ℕ × ℝ) : ∃ N : ℕ, N₀ ≤ N ∧ j ≤ N ∧ 1 ≤ N ∧ 2 * s.1 ≤ N ∧
      (((Icc 1 N).filter (f · = 0)).card : ℝ) + (s.2 + 4 * cost N)
        ≤ (N : ℝ) ^ ((97 : ℝ) / 100) := by
    obtain ⟨N₂, h2⟩ := exists_room s.2
    obtain ⟨N, hN, h1⟩ := hf (N₀ + j + 1 + 2 * s.1 + N₂)
    exact ⟨N, by omega, by omega, by omega, by omega, by linarith [h2 N (by omega)]⟩
  choose F h1 h2 h3 h4 h5 using pick
  -- the board before level `j`, and the possible number of squares used so far
  let s (j : ℕ) : ℕ × ℝ := Nat.rec (0, 0) (fun j s => (s.1 + F j s, s.2 + 4 * cost (F j s))) j
  let N (j : ℕ) : ℕ := F j (s j)
  let o (j : ℕ) : ℕ := (s j).1
  have ho (j : ℕ) : o (j + 1) = o j + N j := rfl
  have hs2 : ∀ j, (s j).2 = ∑ l ∈ range j, 4 * cost (N l) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [sum_range_succ, ← ih]
  have hoj : ∀ j, j ≤ o j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := h3 j (s j); rw [ho]; simp only [N]; omega
  have mono : Monotone o := monotone_nat_of_le_succ fun j => by rw [ho]; omega
  obtain ⟨S, g1, g2, g3⟩ := H (fun _ => Fin 4) N (fun j => ringW (o j) (N j))
    (fun j => ringH (o j) (N j)) f 0 (fun j => h1 j _) (fun _ _ => inferInstance)
    (fun n => ⟨n, fun j hj => hj.trans (h2 j _)⟩)
    (fun j i => by
      have : 2 * o j ≤ N j := h4 j (s j)
      fin_cases i <;> simp [ringW, ringH] <;> omega)
    (fun j => by
      have := h5 j (s j)
      rw [hs2] at this
      simpa [sum_range_succ] using this)
  have hf' (n : ℕ) (hn : 1 ≤ n) : {p : ℕ × Fin 4 | n ∈ S p.1 p.2}.encard = f n := by
    rw [← g3 n hn, ← Set.InjOn.encard_image (f := Prod.fst) (s := {p | n ∈ S p.1 p.2})]
    · congr 1
      ext j
      simp
    · rintro ⟨j, i⟩ hi ⟨j', i'⟩ hi' (rfl : j = j')
      rw [g2 j i i' n hi hi']
  have board (j : ℕ) (i : Fin 4) (u v : ℤ) (h : InFrame (o j) (N j) i u v) :
      InBoard (o (j + 1)) u v ∧ ¬ InBoard (o j) u v := by
    rw [ho]
    exact (inFrame_iff _ _ u v).1 ⟨i, h⟩
  have board_mono {i j : ℕ} (hij : i ≤ j) {u v : ℤ} (h : InBoard (o i) u v) :
      InBoard (o j) u v := by
    have := mono hij
    unfold InBoard at *
    omega
  obtain ⟨k, x, y, h⟩ := glue_blocks (S := fun p : ℕ × Fin 4 => S p.1 p.2)
    (w := fun p => ringW (o p.1) (N p.1) p.2) (h := fun p => ringH (o p.1) (N p.1) p.2)
    (fun p => ringX (o p.1) (N p.1) p.2) (fun p => ringY (o p.1) (N p.1) p.2) (fun _ => ())
    (fun p => g1 p.1 p.2) hf' (by
      rintro ⟨j, i⟩ ⟨j', i'⟩ u v - hp hp'
      have hp : InFrame (o j) (N j) i u v := hp
      have hp' : InFrame (o j') (N j') i' u v := hp'
      rcases lt_trichotomy j j' with hlt | rfl | hlt
      · exact absurd (board_mono hlt (board j i u v hp).1) (board j' i' u v hp').2
      · rw [hp.unique hp']
      · exact absurd (board_mono hlt (board j' i' u v hp').1) (board j i u v hp).2)
  refine ⟨x, y, fun u v => ?_⟩
  have ex : ∃ j, InBoard (o j) u v := by
    refine ⟨u.natAbs + v.natAbs + 1, ?_⟩
    have := hoj (u.natAbs + v.natAbs + 1)
    unfold InBoard
    omega
  classical
  obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := Nat.find_spec ex
    rw [h0] at this
    simp [InBoard, o, s] at this
    omega
  have hin : InBoard (o (j + 1)) u v := hj ▸ Nat.find_spec ex
  have hout : ¬ InBoard (o j) u v := Nat.find_min ex (by omega)
  obtain ⟨i, hi⟩ := (inFrame_iff (o j) (N j) u v).2 ⟨hin, hout⟩
  obtain ⟨q, ⟨hq, -, hc⟩, hu⟩ := (h () u v).1 ⟨(j, i), rfl, hi⟩
  exact ⟨q, ⟨hq, hc⟩, fun q' hq' => hu q' ⟨hq'.1, rfl, hq'.2⟩⟩

end MoreTilings
