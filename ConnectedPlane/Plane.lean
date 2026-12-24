module

public import ConnectedPlane.Rounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic

/-!
# From a rectangle to the plane

Four large rectangles are put round a filled rectangle and filled with new different squares, among
them the least side that is still missing (`Fills.ring`). Infinitely many steps fill the plane with
one square of each side (`Fills.exists_plane`).
-/

@[expose] public section

namespace ConnectedPlane

open Finset SquareTilings

variable {U : Finset ℕ} {x y : ℕ → ℤ}

/-- One step: the rectangle grows in all four directions, and the side `m` is used. -/
lemma Fills.ring {p q : ℤ} {w l : ℕ} (h : Fills U x y (Box p q w l)) {m : ℕ} (hm : 1 ≤ m)
    (hmU : m ∉ U) :
    ∃ (U' : Finset ℕ) (x' y' : ℕ → ℤ) (N : ℕ), 1 ≤ N ∧ m ∈ U' ∧ Extends U x y U' x' y' ∧
      Fills U' x' y' (Box (p - N) (q - N) (w + 2 * N : ℕ) (l + 2 * N : ℕ)) := by
  obtain ⟨N₀, H⟩ := stage
  let a : ℕ := #U + 260
  let N : ℕ := N₀ + a ^ 2 + 4 * m + w + l
  have ha : a ^ 2 ≤ N := by simp only [N]; omega
  have hN1 : 1 ≤ N := by omega
  have hroom := budget (a := a) hN1 (calc
    a ^ 25 ≤ a ^ (2 * 24) := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = (a ^ 2) ^ 24 := pow_mul _ _ _
    _ ≤ N ^ 24 := Nat.pow_le_pow_left ha _)
  have hroot := one_le_root hN1
  obtain ⟨S, hS, hSm, hSx, -, hSd⟩ := H N (by omega) (ι := Fin 4)
    ![N, w + N, N, w + N] ![l + N, N, l + N, N] ![m, 0, 0, 0] U
    (by intro i; fin_cases i <;> simp <;> omega) (by intro i; fin_cases i <;> simp; omega)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp) (by
      simp only [a] at hroom
      push_cast [Fintype.card_fin] at hroom ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) #U])
  have hUS : ∀ i, Disjoint U (S i) := by
    refine fun i ↦ disjoint_right.mpr fun n hn hnU ↦ ?_
    rcases hSx i n hn with hni | hni
    · have hpos := h.pos n hnU
      fin_cases i <;> simp at hni
      · exact hmU (hni ▸ hnU)
      all_goals omega
    · exact hni.1 hnU
  have hSS : ∀ i j, i ≠ j → Disjoint (S i) (S j) := fun i j hij ↦
    disjoint_left.mpr fun n hi hj ↦ hij (hSd i j n hi hj)
  obtain ⟨x₁, y₁, s₁, h₁⟩ := h.add (hS 0) (hUS 0) (p + w) q (by simp [Box]; omega)
  obtain ⟨x₂, y₂, s₂, h₂⟩ := h₁.add (hS 1)
    (disjoint_union_left.mpr ⟨hUS 1, hSS 0 1 (by decide)⟩) (p - N) (q + l) (by simp [Box]; omega)
  obtain ⟨x₃, y₃, s₃, h₃⟩ := h₂.add (hS 2)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hUS 2, hSS 0 2 (by decide)⟩,
      hSS 1 2 (by decide)⟩) (p - N) (q - N) (by simp [Box]; omega)
  obtain ⟨x₄, y₄, s₄, h₄⟩ := h₃.add (hS 3)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hUS 3, hSS 0 3 (by decide)⟩, hSS 1 3 (by decide)⟩, hSS 2 3 (by decide)⟩)
    p (q - N) (by simp [Box]; omega)
  have hm0 : m ∈ S 0 := hSm 0 (by simp; omega)
  refine ⟨_, x₄, y₄, N, hN1, by simp [hm0], ⟨fun n hn ↦ by simp [hn], fun n hn ↦ ?_⟩,
    h₄.congr fun u v ↦ ?_⟩
  · have e₄ := s₄ n (by simp [hn])
    have e₃ := s₃ n (by simp [hn])
    have e₂ := s₂ n (by simp [hn])
    have e₁ := s₁ n hn
    exact ⟨by rw [e₄.1, e₃.1, e₂.1, e₁.1], by rw [e₄.2, e₃.2, e₂.2, e₁.2]⟩
  · simp [Box]
    omega

/-- Squares that fill a rectangle, with the rectangle. -/
structure State where
  U : Finset ℕ
  x : ℕ → ℤ
  y : ℕ → ℤ
  p : ℤ
  q : ℤ
  w : ℕ
  l : ℕ
  fills : Fills U x y (Box p q w l)

/-- The rectangle grows in every direction, and one more of the sides `1, 2, 3, …` is used. -/
lemma State.next (s : State) (k : ℕ) (hk : ∀ i, 1 ≤ i → i ≤ k → i ∈ s.U) :
    ∃ t : State, Extends s.U s.x s.y t.U t.x t.y ∧ (∀ i, 1 ≤ i → i ≤ k + 1 → i ∈ t.U) ∧
      t.p + 1 ≤ s.p ∧ t.q + 1 ≤ s.q ∧ s.p + s.w + 1 ≤ t.p + t.w ∧ s.q + s.l + 1 ≤ t.q + t.l := by
  obtain ⟨m, hm, hmU, hle⟩ : ∃ m, 1 ≤ m ∧ m ∉ s.U ∧ (k + 1 ∈ s.U ∨ m = k + 1) := by
    by_cases h : k + 1 ∈ s.U
    · obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (insert 0 s.U)
      simp only [mem_insert, not_or] at hm
      exact ⟨m, Nat.one_le_iff_ne_zero.mpr hm.1, hm.2, Or.inl h⟩
    · exact ⟨k + 1, by omega, h, Or.inr rfl⟩
  obtain ⟨U', x', y', N, hN, hmU', hext, h⟩ := s.fills.ring hm hmU
  refine ⟨⟨U', x', y', _, _, _, _, h⟩, hext, fun i hi hik ↦ ?_, ?_⟩
  · rcases Nat.lt_or_ge k i with hlt | hge
    · obtain rfl : i = k + 1 := by omega
      rcases hle with hle | rfl
      · exact hext.sub hle
      · exact hmU'
    · exact hext.sub (hk i hi hge)
  · dsimp only
    push_cast
    omega

/-- **From a rectangle to the plane.** The squares that fill the rectangle keep their places. -/
theorem Fills.exists_plane {p q : ℤ} {w l : ℕ} (h : Fills U x y (Box p q w l)) :
    ∃ x' y' : ℕ → ℤ, (∀ n ∈ U, x' n = x n ∧ y' n = y n) ∧
      ∀ u v, ∃! n : ℕ, 1 ≤ n ∧ Box (x' n) (y' n) n n u v := by
  choose! next h1 h2 h3 using State.next
  let f : ℕ → State := fun k ↦ Nat.rec ⟨U, x, y, p, q, w, l, h⟩ (fun k s ↦ next s k) k
  have hf (k : ℕ) : f (k + 1) = next (f k) k := rfl
  have hall : ∀ k i, 1 ≤ i → i ≤ k → i ∈ (f k).U := by
    intro k
    induction k with
    | zero => intro i hi hi'; omega
    | succ k ih => exact h2 _ _ ih
  have hext : ∀ j k, j ≤ k → Extends (f j).U (f j).x (f j).y (f k).U (f k).x (f k).y := by
    intro j k hjk
    induction hjk with
    | refl => exact ⟨Subset.refl _, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    | step _ ih => exact ih.trans (h1 _ _ (hall _))
  have hgrow : ∀ k : ℕ, (f k).p + k ≤ p ∧ (f k).q + k ≤ q ∧ p + w + k ≤ (f k).p + (f k).w ∧
      q + l + k ≤ (f k).q + (f k).l := by
    intro k
    induction k with
    | zero => simp [f]
    | succ k ih =>
      have := h3 (f k) k (hall k)
      rw [← hf] at this
      push_cast
      omega
  let x' : ℕ → ℤ := fun n ↦ (f n).x n
  let y' : ℕ → ℤ := fun n ↦ (f n).y n
  have hlim : ∀ k n, n ∈ (f k).U → x' n = (f k).x n ∧ y' n = (f k).y n := by
    intro k n hn
    have hn' := hall n n ((f k).fills.pos n hn) le_rfl
    rcases le_total k n with hkn | hkn
    · exact (hext k n hkn).same n hn
    · have := (hext n k hkn).same n hn'
      exact ⟨this.1.symm, this.2.symm⟩
  refine ⟨x', y', fun n hn ↦ hlim 0 n hn, fun u v ↦ ?_⟩
  let k : ℕ := (|u - p| + |v - q| + 1).toNat
  have hbox : Box (f k).p (f k).q (f k).w (f k).l u v := by
    have := hgrow k
    have := neg_abs_le (u - p)
    have := le_abs_self (u - p)
    have := neg_abs_le (v - q)
    have := le_abs_self (v - q)
    have : (k : ℤ) = |u - p| + |v - q| + 1 := Int.toNat_of_nonneg (by positivity)
    unfold Box
    omega
  obtain ⟨n, hn, hcov⟩ := (f k).fills.cover u v hbox
  refine ⟨n, ⟨(f k).fills.pos n hn, by rwa [(hlim k n hn).1, (hlim k n hn).2]⟩, ?_⟩
  rintro m ⟨hm, hmcov⟩
  let j := max k m
  have hnj := (hext k j (le_max_left _ _)).sub hn
  have hmj := (hext m j (le_max_right _ _)).sub (hall m m hm le_rfl)
  refine (f j).fills.unique m hmj n hnj u v ?_ ?_
  · rwa [← (hlim j m hmj).1, ← (hlim j m hmj).2]
  · rwa [← (hlim j n hnj).1, ← (hlim j n hnj).2, (hlim k n hn).1, (hlim k n hn).2]

end ConnectedPlane
