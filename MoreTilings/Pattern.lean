module

public import MoreTilings.SurfaceStatement
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# The pattern of placed squares on one face

A face `[0, L)²` contains five squares of side about `L/5` and, in the middle of each of its
sides, a rectangle of about `12 × 6` percent, half of a square across a glued edge. The rest
is cut into 33 rectangles. All corners lie on 18 vertical and 18 horizontal lines, so a piece
is given by four indices of lines, and that the pieces tile the face is an identity between
products of indicator functions of the lines (`pattern_sum`).
-/

@[expose] public section

namespace MoreTilings
open Finset

/-- Indices of the lines through the left, lower, right and upper side of a piece. -/
structure Lines where
  a : Fin 18
  b : Fin 18
  c : Fin 18
  d : Fin 18

/-- The five squares inside a face. -/
def innerLines : Fin 5 → Lines :=
  ![⟨2, 2, 3, 3⟩, ⟨4, 4, 5, 5⟩, ⟨6, 6, 7, 7⟩, ⟨8, 8, 9, 9⟩, ⟨10, 10, 11, 11⟩]

/-- The halves of the squares across glued edges. -/
def sideLines : Side → Lines
  | .left => ⟨0, 14, 12, 15⟩
  | .right => ⟨13, 16, 1, 17⟩
  | .bottom => ⟨14, 0, 15, 12⟩
  | .top => ⟨16, 13, 17, 1⟩

/-- The rectangles that remain. -/
def restLines : List Lines :=
  [⟨0, 0, 3, 2⟩, ⟨0, 2, 2, 14⟩, ⟨0, 4, 4, 1⟩, ⟨0, 15, 12, 4⟩, ⟨2, 3, 4, 14⟩, ⟨3, 0, 14, 2⟩,
    ⟨3, 2, 6, 14⟩, ⟨3, 7, 5, 4⟩, ⟨3, 14, 6, 15⟩, ⟨4, 3, 3, 15⟩, ⟨4, 5, 16, 1⟩, ⟨4, 15, 6, 7⟩,
    ⟨5, 7, 17, 11⟩, ⟨5, 11, 16, 5⟩, ⟨6, 2, 14, 6⟩, ⟨7, 6, 10, 7⟩, ⟨7, 11, 10, 13⟩,
    ⟨8, 0, 9, 8⟩, ⟨8, 9, 10, 6⟩, ⟨9, 0, 1, 9⟩, ⟨10, 9, 1, 16⟩, ⟨10, 11, 1, 1⟩,
    ⟨10, 16, 13, 10⟩, ⟨11, 10, 1, 11⟩, ⟨12, 7, 3, 4⟩, ⟨12, 14, 4, 7⟩, ⟨13, 17, 1, 10⟩,
    ⟨14, 9, 8, 6⟩, ⟨14, 12, 8, 9⟩, ⟨15, 0, 8, 12⟩, ⟨16, 11, 7, 13⟩, ⟨17, 7, 10, 11⟩,
    ⟨17, 13, 10, 1⟩]

/-- Positions of the vertical lines in percent of `L`, up to small changes. -/
def nomX : Fin 18 → ℕ := ![0, 100, 4, 24, 22, 42, 40, 60, 58, 78, 76, 96, 6, 94, 44, 56, 44, 56]
@[inherit_doc nomX] def nomY : Fin 18 → ℕ :=
  ![0, 100, 22, 42, 76, 96, 40, 60, 4, 24, 58, 78, 6, 94, 44, 56, 44, 56]

/-- A line is at most `L / 2000` away from its position in percent. -/
def Near (L : ℕ) (nom X : Fin 18 → ℕ) : Prop :=
  ∀ i, 2000 * X i ≤ 20 * nom i * L + L ∧ 20 * nom i * L ≤ 2000 * X i + L

/-- The piece between the given lines. -/
def box (X Y : Fin 18 → ℕ) (q : Lines) : Rect := ⟨X q.a, Y q.b, X q.c - X q.a, Y q.d - Y q.b⟩

/-- Index type of the pieces of a face. -/
abbrev Piece : Type := Fin 5 ⊕ Side ⊕ Fin restLines.length

def pieceLines : Piece → Lines :=
  Sum.elim innerLines (Sum.elim sideLines fun j => restLines[j])

theorem piece_size (k : Piece) :
    nomX (pieceLines k).a + 2 ≤ nomX (pieceLines k).c ∧
      nomX (pieceLines k).c ≤ nomX (pieceLines k).a + 26 ∧
      nomY (pieceLines k).b + 2 ≤ nomY (pieceLines k).d ∧
      nomY (pieceLines k).d ≤ nomY (pieceLines k).b + 26 := by
  revert k
  decide

/-- The pieces tile the face, as an identity between indicator functions of the lines. -/
theorem pattern_sum (α β : Fin 18 → ℤ) :
    ∑ k, (α (pieceLines k).a - α (pieceLines k).c) * (β (pieceLines k).b - β (pieceLines k).d) =
      (α 0 - α 1) * (β 0 - β 1) := by
  have hs (g : Side → ℤ) : ∑ s, g s = g .left + g .right + g .bottom + g .top := by
    rw [show (univ : Finset Side) = {.left, .right, .bottom, .top} from rfl]
    simp [add_assoc]
  have hr : ∑ j : Fin restLines.length, (α restLines[j].a - α restLines[j].c) *
      (β restLines[j].b - β restLines[j].d) =
      (restLines.map fun q => (α q.a - α q.c) * (β q.b - β q.d)).sum :=
    Fin.sum_univ_fun_getElem restLines fun q => (α q.a - α q.c) * (β q.b - β q.d)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [pieceLines, Sum.elim_inl, Sum.elim_inr]
  rw [hs, hr]
  simp only [Fin.sum_univ_five, innerLines, sideLines, restLines, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Matrix.cons_val]
  ring

theorem Near.gap {L m : ℕ} {nom X : Fin 18 → ℕ} (h : Near L nom X) {i j : Fin 18}
    (hij : nom i + m ≤ nom j) : 2000 * X i + 20 * m * L ≤ 2000 * X j + 2 * L := by
  have h1 := (h i).1
  have h2 := (h j).2
  have h3 : 20 * (nom i + m) * L ≤ 20 * nom j * L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hij)
  rw [Nat.mul_add, Nat.add_mul] at h3
  omega

theorem Near.gap_le {L m : ℕ} {nom X : Fin 18 → ℕ} (h : Near L nom X) {i j : Fin 18}
    (hij : nom j ≤ nom i + m) : 2000 * X j ≤ 2000 * X i + 20 * m * L + 2 * L := by
  have h1 := (h i).2
  have h2 := (h j).1
  have h3 : 20 * nom j * L ≤ 20 * (nom i + m) * L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hij)
  rw [Nat.mul_add, Nat.add_mul] at h3
  omega

/-- Widths and heights of the pieces are between `1.9` and `26.1` percent of `L`. -/
theorem box_size {L : ℕ} {X Y : Fin 18 → ℕ} (hX : Near L nomX X) (hY : Near L nomY Y)
    (k : Piece) : (X (pieceLines k).a ≤ X (pieceLines k).c ∧
        Y (pieceLines k).b ≤ Y (pieceLines k).d) ∧
      (38 * L ≤ 2000 * (box X Y (pieceLines k)).w ∧
        2000 * (box X Y (pieceLines k)).w ≤ 522 * L) ∧
      38 * L ≤ 2000 * (box X Y (pieceLines k)).h ∧
        2000 * (box X Y (pieceLines k)).h ≤ 522 * L := by
  obtain ⟨h1, h2, h3, h4⟩ := piece_size k
  have g1 := hX.gap h1
  have g2 := hX.gap_le h2
  have g3 := hY.gap h3
  have g4 := hY.gap_le h4
  simp only [box]
  omega

/-- The pieces do not reach beyond the face. -/
theorem right_le {L : ℕ} {X Y : Fin 18 → ℕ} (hX : Near L nomX X) (hY : Near L nomY Y)
    (hX1 : X 1 = L) (hY1 : Y 1 = L) (k : Piece) :
    (box X Y (pieceLines k)).x + (box X Y (pieceLines k)).w ≤ L ∧
      (box X Y (pieceLines k)).y + (box X Y (pieceLines k)).h ≤ L := by
  have inner (i : Fin 18) : (i = 1 ∨ nomX i + 4 ≤ nomX 1) ∧ (i = 1 ∨ nomY i + 4 ≤ nomY 1) := by
    revert i
    decide
  have h1 : X (pieceLines k).c ≤ L := by
    rcases (inner (pieceLines k).c).1 with h | h
    · rw [h, hX1]
    · have := hX.gap h; omega
  have h2 : Y (pieceLines k).d ≤ L := by
    rcases (inner (pieceLines k).d).2 with h | h
    · rw [h, hY1]
    · have := hY.gap h; omega
  obtain ⟨⟨h3, h4⟩, -⟩ := box_size hX hY k
  simp only [box]
  omega

/-- **The pattern.** Every cell of a face lies in exactly one piece. -/
theorem pattern_tiles {L : ℕ} {X Y : Fin 18 → ℕ} (hX : Near L nomX X) (hY : Near L nomY Y)
    (hX0 : X 0 = 0) (hX1 : X 1 = L) (hY0 : Y 0 = 0) (hY1 : Y 1 = L) {u v : ℕ}
    (hu : u < L) (hv : v < L) : ∃! k, (box X Y (pieceLines k)).Contains u v := by
  classical
  have ind {Z : Fin 18 → ℕ} {t : ℕ} {i j : Fin 18} (h : Z i ≤ Z j) :
      ((if Z i ≤ t then 1 else 0 : ℤ) - if Z j ≤ t then 1 else 0) =
        if Z i ≤ t ∧ t < Z i + (Z j - Z i) then 1 else 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have mul_ind (p q : Prop) [Decidable p] [Decidable q] :
      (if p then 1 else 0 : ℤ) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have h := pattern_sum (fun i => if X i ≤ u then 1 else 0) (fun i => if Y i ≤ v then 1 else 0)
  have h1 (k : Piece) : ((if X (pieceLines k).a ≤ u then 1 else 0 : ℤ) -
      if X (pieceLines k).c ≤ u then 1 else 0) * ((if Y (pieceLines k).b ≤ v then 1 else 0 : ℤ) -
      if Y (pieceLines k).d ≤ v then 1 else 0) =
        if (box X Y (pieceLines k)).Contains u v then 1 else 0 := by
    obtain ⟨⟨g1, g2⟩, -⟩ := box_size hX hY k
    rw [ind g1, ind g2, mul_ind]
    split_ifs with p q q
    · rfl
    · exact absurd p q
    · exact absurd q p
    · rfl
  simp only [h1, hX0, hX1, hY0, hY1, Nat.zero_le, ite_true, not_le.mpr hu, not_le.mpr hv,
    ite_false] at h
  rw [sum_boole] at h
  obtain ⟨k, hk⟩ := card_eq_one.mp (show #{k | (box X Y (pieceLines k)).Contains u v} = 1 by
    exact_mod_cast h.trans (by norm_num : ((1 : ℤ) - 0) * (1 - 0) = 1))
  have mem (k' : Piece) : (box X Y (pieceLines k')).Contains u v ↔ k' = k := by
    rw [← mem_singleton, ← hk, mem_filter_univ]
  exact ⟨k, (mem k).2 rfl, fun k' h' => (mem k').1 h'⟩

/-- The placed pieces: the squares inside the face and the halves at its sides. -/
def placedLines : Fin 5 ⊕ Side → Lines := Sum.elim innerLines sideLines

/-- Every vertical and every horizontal line across the face passes through the interior of a
placed piece. -/
theorem no_line {L : ℕ} (hL : 0 < L) {X Y : Fin 18 → ℕ} (hX : Near L nomX X) (hY : Near L nomY Y)
    (hX0 : X 0 = 0) (hX1 : X 1 = L) (hY0 : Y 0 = 0) (hY1 : Y 1 = L) {t : ℕ} (h0 : 0 < t)
    (ht : t < L) :
    (∃ k, X (placedLines k).a < t ∧ t < X (placedLines k).c) ∧
      ∃ k, Y (placedLines k).b < t ∧ t < Y (placedLines k).d := by
  constructor
  · have g1 := hX.gap (m := 2) (i := 2) (j := 12) (by decide)
    have g2 := hX.gap (m := 2) (i := 4) (j := 3) (by decide)
    have g3 := hX.gap (m := 2) (i := 6) (j := 5) (by decide)
    have g4 := hX.gap (m := 2) (i := 8) (j := 7) (by decide)
    have g5 := hX.gap (m := 2) (i := 10) (j := 9) (by decide)
    have g6 := hX.gap (m := 2) (i := 13) (j := 11) (by decide)
    by_cases c1 : t < X 12
    · exact ⟨.inr .left, (by change X 0 < t; omega), c1⟩
    by_cases c2 : t < X 3
    · exact ⟨.inl 0, (by change X 2 < t; omega), c2⟩
    by_cases c3 : t < X 5
    · exact ⟨.inl 1, (by change X 4 < t; omega), c3⟩
    by_cases c4 : t < X 7
    · exact ⟨.inl 2, (by change X 6 < t; omega), c4⟩
    by_cases c5 : t < X 9
    · exact ⟨.inl 3, (by change X 8 < t; omega), c5⟩
    by_cases c6 : t < X 11
    · exact ⟨.inl 4, (by change X 10 < t; omega), c6⟩
    exact ⟨.inr .right, (by change X 13 < t; omega), (by change t < X 1; omega)⟩
  · have g1 := hY.gap (m := 2) (i := 8) (j := 12) (by decide)
    have g2 := hY.gap (m := 2) (i := 2) (j := 9) (by decide)
    have g3 := hY.gap (m := 2) (i := 6) (j := 3) (by decide)
    have g4 := hY.gap (m := 2) (i := 10) (j := 7) (by decide)
    have g5 := hY.gap (m := 2) (i := 4) (j := 11) (by decide)
    have g6 := hY.gap (m := 2) (i := 13) (j := 5) (by decide)
    by_cases c1 : t < Y 12
    · exact ⟨.inr .bottom, (by change Y 0 < t; omega), c1⟩
    by_cases c2 : t < Y 9
    · exact ⟨.inl 3, (by change Y 8 < t; omega), c2⟩
    by_cases c3 : t < Y 3
    · exact ⟨.inl 0, (by change Y 2 < t; omega), c3⟩
    by_cases c4 : t < Y 7
    · exact ⟨.inl 2, (by change Y 6 < t; omega), c4⟩
    by_cases c5 : t < Y 11
    · exact ⟨.inl 4, (by change Y 10 < t; omega), c5⟩
    by_cases c6 : t < Y 5
    · exact ⟨.inl 1, (by change Y 4 < t; omega), c6⟩
    exact ⟨.inr .top, (by change Y 13 < t; omega), (by change t < Y 1; omega)⟩

end MoreTilings
