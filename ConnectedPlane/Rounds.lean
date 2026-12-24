module

public import ConnectedPlane.Fill
public import ConnectedPlane.Sequences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity

/-!
# From the first region to a rectangle

`Region` is a rectangle without three corner pieces, one of them with two steps. Eight squares, one
on each complete side and four in the corners of the outline, give a larger region of this shape
(`Fills.round`). After many rounds the missing pieces are large, and the filling lemma fills them
(`Fills.exists_box`).
-/

@[expose] public section

namespace ConnectedPlane

open Finset SquareTilings

/-- The rectangle `[l, r) × [b, t)` without the cells to the left of `a` and below `-89`, to the
right of `-33` and below `d`, to the right of `e` and below `-156`, to the right of `566` and above
`h`. -/
def Region (l r b t a d e h : ℤ) (u v : ℤ) : Prop :=
  (l ≤ u ∧ u < r ∧ b ≤ v ∧ v < t) ∧ ¬ (u < a ∧ v < -89) ∧ ¬ (-33 ≤ u ∧ v < d) ∧
    ¬ (e ≤ u ∧ v < -156) ∧ ¬ (566 ≤ u ∧ h ≤ v)

/-- The region after `i / 2` rounds. -/
def region (i : ℕ) : ℤ → ℤ → Prop :=
  Region (566 - side 2 (i + 1)) (566 + side 1 i) (-89 - side 0 i) (-89 + side 2 i)
    (-33 - side 0 (i + 1)) (-156 - side 3 i) (-33 + side 3 (i + 1)) (-156 + side 1 (i + 1))

/-- `(U', x', y')` has all squares of `(U, x, y)` at the same places. -/
structure Extends (U : Finset ℕ) (x y : ℕ → ℤ) (U' : Finset ℕ) (x' y' : ℕ → ℤ) : Prop where
  sub : U ⊆ U'
  same : ∀ n ∈ U, x' n = x n ∧ y' n = y n

lemma Extends.trans {U V W : Finset ℕ} {x y x' y' x'' y'' : ℕ → ℤ} (h : Extends U x y V x' y')
    (h' : Extends V x' y' W x'' y'') : Extends U x y W x'' y'' :=
  ⟨h.sub.trans h'.sub, fun n hn ↦
    ⟨(h'.same n (h.sub hn)).1.trans (h.same n hn).1,
      (h'.same n (h.sub hn)).2.trans (h.same n hn).2⟩⟩

variable {U : Finset ℕ} {x y : ℕ → ℤ} {R R' : ℤ → ℤ → Prop}

/-- A new square is put beside the region `R` and gives the region `R'`. -/
lemma Fills.step (h : Fills U x y R) {c : Fin 4} {i : ℕ} (hU : side c i ∉ U) (a b : ℤ)
    (hR : ∀ u v, Box a b (side c i) (side c i) u v → ¬ R u v)
    (hR' : ∀ u v, R u v ∨ Box a b (side c i) (side c i) u v ↔ R' u v) :
    ∃ x' y' : ℕ → ℤ, Extends U x y (insert (side c i) U) x' y' ∧
      Fills (insert (side c i) U) x' y' R' := by
  obtain ⟨x', y', hs, h'⟩ := h.add_square (side_lt c i).1 hU a b hR
  rw [union_comm, ← insert_eq] at h'
  exact ⟨x', y', ⟨subset_insert _ _, hs⟩, h'.congr hR'⟩

/-- One round of eight squares. -/
lemma Fills.round {i : ℕ} (h : Fills U x y (region i))
    (hU : ∀ c, side c (i + 1) ∉ U ∧ side c (i + 2) ∉ U) :
    ∃ (U' : Finset ℕ) (x' y' : ℕ → ℤ), Extends U x y U' x' y' ∧ Fills U' x' y' (region (i + 2)) ∧
      (∀ n ∈ U', n ∈ U ∨ ∃ c, n = side c (i + 1) ∨ n = side c (i + 2)) ∧ #U' ≤ #U + 8 := by
  have b₀ := side_bounds i
  have b₁ := side_bounds (i + 1)
  have e₀ := side_add 0 i
  have e₁ := side_add 1 i
  have e₂ := side_add 2 i
  have e₃ := side_add 3 i
  have f₀ := side_add 0 (i + 1)
  have f₁ := side_add 1 (i + 1)
  have f₂ := side_add 2 (i + 1)
  have f₃ := side_add 3 (i + 1)
  simp only [add_assoc, Nat.reduceAdd] at b₁ f₀ f₁ f₂ f₃
  unfold region at h
  obtain ⟨x₁, y₁, s₁, h⟩ := h.step (c := 2) (i := i + 1) (hU 2).1
    (566 - side 2 (i + 1)) (-89 + side 2 i)
    (R' := Region (566 - side 2 (i + 1)) (566 + side 1 i) (-89 - side 0 i) (-89 + side 2 (i + 2))
      (-33 - side 0 (i + 1)) (-156 - side 3 i) (-33 + side 3 (i + 1)) (-156 + side 1 (i + 1)))
    (by unfold Region Box; omega) (by unfold Region Box; omega)
  obtain ⟨x₂, y₂, s₂, h⟩ := h.step (c := 2) (i := i + 2) (by simp [side_inj, hU])
    (566 - side 2 (i + 3)) (-89)
    (R' := Region (566 - side 2 (i + 3)) (566 + side 1 i) (-89 - side 0 i) (-89 + side 2 (i + 2))
      (-33 - side 0 (i + 1)) (-156 - side 3 i) (-33 + side 3 (i + 1)) (-156 + side 1 (i + 1)))
    (by unfold Region Box; omega) (by unfold Region Box; omega)
  obtain ⟨x₃, y₃, s₃, h⟩ := h.step (c := 0) (i := i + 1) (by simp [side_inj, hU])
    (-33 - side 0 (i + 1)) (-89 - side 0 (i + 2))
    (R' := Region (566 - side 2 (i + 3)) (566 + side 1 i) (-89 - side 0 (i + 2))
      (-89 + side 2 (i + 2)) (-33 - side 0 (i + 1)) (-156 - side 3 i) (-33 + side 3 (i + 1))
      (-156 + side 1 (i + 1)))
    (by unfold Region Box; omega) (by unfold Region Box; omega)
  obtain ⟨x₄, y₄, s₄, h⟩ := h.step (c := 1) (i := i + 1) (by simp [side_inj, hU])
    (566 + side 1 i) (-156)
    (R' := Region (566 - side 2 (i + 3)) (566 + side 1 (i + 2)) (-89 - side 0 (i + 2))
      (-89 + side 2 (i + 2)) (-33 - side 0 (i + 1)) (-156 - side 3 i) (-33 + side 3 (i + 1))
      (-156 + side 1 (i + 1)))
    (by unfold Region Box; omega) (by unfold Region Box; omega)
  obtain ⟨x₅, y₅, s₅, h⟩ := h.step (c := 0) (i := i + 2) (by simp [side_inj, hU])
    (-33 - side 0 (i + 3)) (-89 - side 0 (i + 2))
    (R' := Region (566 - side 2 (i + 3)) (566 + side 1 (i + 2)) (-89 - side 0 (i + 2))
      (-89 + side 2 (i + 2)) (-33 - side 0 (i + 3)) (-156 - side 3 i) (-33 + side 3 (i + 1))
      (-156 + side 1 (i + 1)))
    (by unfold Region Box; omega) (by unfold Region Box; omega)
  obtain ⟨x₆, y₆, s₆, h⟩ := h.step (c := 1) (i := i + 2) (by simp [side_inj, hU])
    566 (-156 + side 1 (i + 1))
    (R' := Region (566 - side 2 (i + 3)) (566 + side 1 (i + 2)) (-89 - side 0 (i + 2))
      (-89 + side 2 (i + 2)) (-33 - side 0 (i + 3)) (-156 - side 3 i) (-33 + side 3 (i + 1))
      (-156 + side 1 (i + 3)))
    (by unfold Region Box; omega) (by unfold Region Box; omega)
  obtain ⟨x₇, y₇, s₇, h⟩ := h.step (c := 3) (i := i + 1) (by simp [side_inj, hU])
    (-33) (-156 - side 3 (i + 2))
    (R' := Region (566 - side 2 (i + 3)) (566 + side 1 (i + 2)) (-89 - side 0 (i + 2))
      (-89 + side 2 (i + 2)) (-33 - side 0 (i + 3)) (-156 - side 3 (i + 2)) (-33 + side 3 (i + 1))
      (-156 + side 1 (i + 3)))
    (by unfold Region Box; omega) (by unfold Region Box; omega)
  obtain ⟨x₈, y₈, s₈, h⟩ := h.step (c := 3) (i := i + 2) (by simp [side_inj, hU])
    (-33 + side 3 (i + 1)) (-156 - side 3 (i + 2)) (R' := region (i + 2))
    (by unfold Region Box; omega)
    (by unfold region Region Box; simp only [add_assoc, Nat.reduceAdd]; omega)
  refine ⟨_, x₈, y₈, s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans (s₇.trans s₈)))))),
    h, fun n hn ↦ ?_, ?_⟩
  · simp only [mem_insert] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hn
    on_goal 9 => exact .inl hn
    all_goals first | exact .inr ⟨_, .inl rfl⟩ | exact .inr ⟨_, .inr rfl⟩
  · iterate 8 refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact le_rfl

/-- After `j` rounds the new sides are the terms of the four sequences with the indices
`1, …, 2 * j`. -/
lemma Fills.rounds (h : Fills U x y (region 0)) (hU : ∀ c i, side c (i + 1) ∉ U) (j : ℕ) :
    ∃ (U' : Finset ℕ) (x' y' : ℕ → ℤ), Extends U x y U' x' y' ∧ Fills U' x' y' (region (2 * j)) ∧
      (∀ n ∈ U', n ∈ U ∨ ∃ c, ∃ i ≤ 2 * j, n = side c i) ∧ #U' ≤ #U + 8 * j := by
  induction j with
  | zero => exact ⟨U, x, y, ⟨Subset.refl _, fun _ _ ↦ ⟨rfl, rfl⟩⟩, h, fun n hn ↦ .inl hn, le_rfl⟩
  | succ j ih =>
    obtain ⟨U₁, x₁, y₁, s₁, h₁, m₁, c₁⟩ := ih
    have new : ∀ c i, 2 * j < i + 1 → side c (i + 1) ∉ U₁ := by
      intro c i hi hn
      rcases m₁ _ hn with hn | ⟨d, k, hk, e⟩
      · exact hU c i hn
      · have := (side_inj.mp e).2
        omega
    obtain ⟨U₂, x₂, y₂, s₂, h₂, m₂, c₂⟩ :=
      h₁.round fun c ↦ ⟨new c _ (by omega), new c _ (by omega)⟩
    refine ⟨U₂, x₂, y₂, s₁.trans s₂, h₂, fun n hn ↦ ?_, by omega⟩
    rcases m₂ n hn with hn | ⟨c, rfl | rfl⟩
    · exact (m₁ n hn).imp id fun ⟨c, i, hi, e⟩ ↦ ⟨c, i, by omega, e⟩
    · exact .inr ⟨c, _, by omega, rfl⟩
    · exact .inr ⟨c, _, by omega, rfl⟩

/-- Several tiled rectangles are put beside the region. -/
lemma Fills.add_all {ι : Type} (h : Fills U x y R) {w l : ι → ℕ} {S : ι → Finset ℕ}
    (hS : ∀ i, TilesRect (w i) (l i) (S i)) (hU : ∀ i, Disjoint U (S i))
    (hd : ∀ i j n, n ∈ S i → n ∈ S j → i = j) (a b : ι → ℤ)
    (hR : ∀ i u v, Box (a i) (b i) (w i) (l i) u v → ¬ R u v)
    (hB : ∀ i j, i ≠ j → ∀ u v, Box (a i) (b i) (w i) (l i) u v →
      ¬ Box (a j) (b j) (w j) (l j) u v) (t : Finset ι) :
    ∃ (U' : Finset ℕ) (x' y' : ℕ → ℤ), Extends U x y U' x' y' ∧
      (∀ n ∈ U', n ∈ U ∨ ∃ i ∈ t, n ∈ S i) ∧
      Fills U' x' y' fun u v ↦ R u v ∨ ∃ i ∈ t, Box (a i) (b i) (w i) (l i) u v := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨U, x, y, ⟨Subset.refl _, fun _ _ ↦ ⟨rfl, rfl⟩⟩, fun n hn ↦ .inl hn, h.congr (by simp)⟩
  | insert i t hi ih =>
    obtain ⟨U₁, x₁, y₁, s₁, m₁, h₁⟩ := ih
    have hdis : Disjoint U₁ (S i) := disjoint_left.mpr fun n hn hni ↦ by
      rcases m₁ n hn with hn | ⟨j, hj, hnj⟩
      · exact disjoint_left.mp (hU i) hn hni
      · exact hi (hd i j n hni hnj ▸ hj)
    obtain ⟨x₂, y₂, s₂, h₂⟩ := h₁.add (hS i) hdis (a i) (b i) (by
      rintro u v hb (hr | ⟨j, hj, hr⟩)
      · exact hR i u v hb hr
      · exact hB i j (fun e ↦ hi (e ▸ hj)) u v hb hr)
    refine ⟨_, x₂, y₂, s₁.trans ⟨subset_union_left, s₂⟩, fun n hn ↦ ?_, h₂.congr fun u v ↦ ?_⟩
    · rcases mem_union.mp hn with hn | hn
      · exact (m₁ n hn).imp id fun ⟨j, hj, e⟩ ↦ ⟨j, mem_insert_of_mem hj, e⟩
      · exact .inr ⟨i, mem_insert_self i t, hn⟩
    · simp only [mem_insert, exists_eq_or_imp]
      rw [or_assoc, or_comm (b := Box _ _ _ _ _ _)]

/-! ### The missing pieces

They are cut into six rectangles: the lower left piece into three, the lower right piece into one
below the other step and one beside it, and the upper right piece is one rectangle. -/

/-- The width of the lower left piece. -/
def pieceWidth (i : ℕ) : ℕ := side 2 (i + 1) - side 0 (i + 1) - 599

def pieceThird (i : ℕ) : ℕ := pieceWidth i / 3

def pieceW (i : ℕ) : Fin 6 → ℕ :=
  ![pieceThird i, pieceThird i, pieceWidth i - 2 * pieceThird i, 599 + side 1 i,
    599 + side 1 i - side 3 (i + 1), side 1 i]

def pieceL (i : ℕ) : Fin 6 → ℕ :=
  ![side 0 i, side 0 i, side 0 i, side 0 i - side 3 i - 67, side 3 i,
    67 + side 2 i - side 1 (i + 1)]

def pieceX (i : ℕ) : Fin 6 → ℤ :=
  ![566 - side 2 (i + 1), 566 - side 2 (i + 1) + pieceThird i,
    566 - side 2 (i + 1) + 2 * pieceThird i, -33, -33 + side 3 (i + 1), 566]

def pieceY (i : ℕ) : Fin 6 → ℤ :=
  ![-89 - side 0 i, -89 - side 0 i, -89 - side 0 i, -89 - side 0 i, -156 - side 3 i,
    -156 + side 1 (i + 1)]

/-- The cells of the rectangle number `k`. -/
def Piece (i : ℕ) (k : Fin 6) : ℤ → ℤ → Prop :=
  Box (pieceX i k) (pieceY i k) (pieceW i k) (pieceL i k)

lemma pieceWidth_add {i : ℕ} : pieceWidth i + side 0 (i + 1) + 599 = side 2 (i + 1) := by
  have := side_bounds i
  have := side_bounds (i + 1)
  have := side_lt 2 i
  have := (side_lt 0 (i + 1)).2
  unfold pieceWidth
  omega

lemma piece_sizes {i : ℕ} (h : Balanced i) (k : Fin 6) :
    side 0 i + side 3 i ≤ 4 * pieceW i k ∧ pieceW i k ≤ 4 * (side 0 i + side 3 i) ∧
      side 0 i + side 3 i ≤ 4 * pieceL i k ∧ pieceL i k ≤ 4 * (side 0 i + side 3 i) := by
  have := side_bounds i
  have := pieceWidth_add (i := i)
  have : pieceThird i = pieceWidth i / 3 := rfl
  unfold Balanced at h
  fin_cases k <;> simp [pieceW, pieceL] <;> omega

lemma piece_outside {i : ℕ} (k : Fin 6) (u v : ℤ) (hk : Piece i k u v) : ¬ region i u v := by
  have := side_bounds i
  have := pieceWidth_add (i := i)
  have : pieceThird i = pieceWidth i / 3 := rfl
  unfold region Region
  fin_cases k <;> simp [Piece, pieceX, pieceY, pieceW, pieceL, Box] at hk <;> omega

lemma piece_apart {i : ℕ} (k m : Fin 6) (hkm : k ≠ m) (u v : ℤ) (hk : Piece i k u v) :
    ¬ Piece i m u v := by
  have := side_bounds i
  have := pieceWidth_add (i := i)
  have : pieceThird i = pieceWidth i / 3 := rfl
  fin_cases k <;> fin_cases m <;> first
    | exact absurd rfl hkm
    | simp [Piece, pieceX, pieceY, pieceW, pieceL, Box] at hk ⊢
      omega

lemma region_or_piece {i : ℕ} (u v : ℤ) : (region i u v ∨ ∃ k, Piece i k u v) ↔
    Box (566 - side 2 (i + 1)) (-89 - side 0 i) (side 2 (i + 1) + side 1 i : ℕ)
      (side 0 i + side 2 i : ℕ) u v := by
  have := side_bounds i
  have := pieceWidth_add (i := i)
  have : pieceThird i = pieceWidth i / 3 := rfl
  simp [Fin.exists_fin_succ, Piece, pieceX, pieceY, pieceW, pieceL, region, Region, Box]
  omega

/-- Powers of two outgrow the number of sides. -/
lemma exists_pow (M : ℕ) : ∃ k : ℕ, 2 ≤ k ∧ M ≤ 2 ^ k ∧ (M + 8 * k) ^ 25 ≤ (2 ^ k) ^ 24 := by
  have key : ∀ j : ℕ, (9 * (j + 20)) ^ 2 ≤ 2 ^ (j + 20) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      calc (9 * (j + 1 + 20)) ^ 2 ≤ (9 * (j + 1 + 20)) ^ 2 + (81 * j ^ 2 + 3078 * j + 29079) :=
            Nat.le_add_right _ _
        _ = 2 * (9 * (j + 20)) ^ 2 := by ring
        _ ≤ 2 * 2 ^ (j + 20) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (j + 1 + 20) := by ring
  have hk := key M
  refine ⟨M + 20, by omega, ?_, ?_⟩
  · nlinarith
  · calc (M + 8 * (M + 20)) ^ 25 ≤ (9 * (M + 20)) ^ 25 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (9 * (M + 20)) ^ (2 * 24) := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ = ((9 * (M + 20)) ^ 2) ^ 24 := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left hk _

/-- **From the first region to a rectangle**, with new different squares. The missing pieces are
cut into the six rectangles `Piece`. -/
theorem Fills.exists_box (h : Fills U x y (region 0)) (hU : ∀ c i, side c (i + 1) ∉ U) :
    ∃ (U' : Finset ℕ) (x' y' : ℕ → ℤ) (p q : ℤ) (w l : ℕ), Extends U x y U' x' y' ∧
      Fills U' x' y' (Box p q w l) := by
  obtain ⟨N₀, H⟩ := avoiding
  obtain ⟨j, hj, hj1, hj2⟩ := exists_pow (N₀ + #U + 96)
  obtain ⟨U₁, x₁, y₁, s₁, h₁, -, c₁⟩ := h.rounds hU j
  have p₀ := pow_le_side 0 j
  have bal : Balanced (2 * j) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ 2 * j by omega)
    exact hk ▸ balanced k
  generalize 2 * j = i at *
  let N : ℕ := side 0 i + side 3 i
  have hN : 2 ^ j ≤ N := p₀.trans (Nat.le_add_right _ _)
  have hN1 : 1 ≤ N := Nat.one_le_two_pow.trans hN
  have hroom := budget (a := #U₁ + 96) hN1
    ((Nat.pow_le_pow_left (by omega) 25).trans (hj2.trans (Nat.pow_le_pow_left hN 24)))
  have hroot := one_le_root hN1
  obtain ⟨S, hS, hSx, -, hSd⟩ := H N (by omega) (pieceW i) (pieceL i) U₁ (piece_sizes bal) (by
    rw [Fintype.card_fin]
    push_cast at hroom ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) #U₁])
  obtain ⟨U₂, x₂, y₂, s₂, -, h₂⟩ := h₁.add_all hS
    (fun k ↦ disjoint_right.mpr fun n hn ↦ (hSx k n hn).1) hSd (pieceX i) (pieceY i)
    piece_outside piece_apart univ
  exact ⟨U₂, x₂, y₂, _, _, _, _, s₁.trans s₂, h₂.congr fun u v ↦ by
    simpa only [mem_univ, true_and, Piece] using region_or_piece u v⟩

end ConnectedPlane
