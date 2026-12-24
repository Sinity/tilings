module

public import Triangles.Cells
public import Mathlib.Data.Finset.Insert
import Mathlib.Tactic

/-!
# A rhombus in which three sides occur once

A rhombus of side `65` can be cut into `21` triangles: the sides `32`, `33` and `65` occur once,
and nine other sides occur twice. In oblique coordinates the rhombus is the square `[0, 65] × [0,
65]`. The triangle of side `65` that points down is one half of it. The other half consists of
triangles of sides `32` and `33` that point up, and of a rectangle `[0, 32] × [0, 33]` made of
nine different squares, which are cut in two.

`exists_grid` starts from a tiling by squares, cuts the squares with the sides `65 c`, `c ∈ C`, in
this way, and all other squares in two halves.
-/

@[expose] public section

namespace Triangles
open Finset

/-- One half of the square of side `n` with lower left corner `(x, y)` contains the cell: the
triangle that points down if `d` is true, otherwise the one that points up. -/
def HalfHas (x y : ℤ) (d : Bool) (n : ℕ) (e i j : ℤ) : Prop :=
  if d then DownHas (x + n) (y + n) n e i j else UpHas x y n e i j

variable {x y e i j : ℤ} {d : Bool} {n : ℕ}

theorem HalfHas.mem (h : HalfHas x y d n e i j) (he : e = 0 ∨ e = 1) :
    (x ≤ i ∧ i < x + n) ∧ (y ≤ j ∧ j < y + n) := by
  cases d <;> simp only [HalfHas, UpHas, DownHas, ite_true, ite_false, Bool.false_eq_true] at h <;>
    omega

/-- A cell of the square lies in exactly one of the halves. -/
theorem halfHas_true_iff (h : (x ≤ i ∧ i < x + n) ∧ (y ≤ j ∧ j < y + n)) (_he : e = 0 ∨ e = 1) :
    HalfHas x y true n e i j ↔ ¬HalfHas x y false n e i j := by
  simp only [HalfHas, UpHas, DownHas, ite_true, ite_false, Bool.false_eq_true]
  omega

theorem halfHas_shift (X Y : ℤ) :
    HalfHas (x + X) (y + Y) d n e i j ↔ HalfHas X Y d n e (i - x) (j - y) := by
  cases d <;> simp only [HalfHas, UpHas, DownHas, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- Scaling by `c`: the cell `(e, i, j)` lies in the cell `(i / c, j / c)` of the coarse grid, and
the first argument on the right says in which half of it. -/
theorem halfHas_scale {c : ℕ} (hc : 0 < c) (X Y : ℤ) : HalfHas (c * X) (c * Y) d (c * n) e i j ↔
    HalfHas X Y d n ((i + j + e) / c - i / c - j / c) (i / c) (j / c) := by
  have hc : (0 : ℤ) < c := by exact_mod_cast hc
  have le : ∀ a b : ℤ, a ≤ b / c ↔ c * a ≤ b := fun a b => by
    rw [Int.le_ediv_iff_mul_le hc, mul_comm]
  have lt : ∀ a b : ℤ, b / c < a ↔ b < c * a := fun a b => by
    rw [Int.ediv_lt_iff_lt_mul hc, mul_comm]
  cases d
  · simp only [HalfHas, UpHas, ite_false, Bool.false_eq_true, le]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have := lt (X + Y + n) (i + j + e)
    push_cast
    rw [show i / c + j / c + 1 + ((i + j + e) / c - i / c - j / c) ≤ X + Y + n ↔
      (i + j + e) / c < X + Y + n by omega, this, mul_add, mul_add]
    omega
  · simp only [HalfHas, DownHas, ite_true, lt]
    push_cast
    rw [mul_add, mul_add]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have := le (X + Y + n) (i + j + e)
    rw [show X + n + (Y + n) ≤ i / c + j / c + ((i + j + e) / c - i / c - j / c) + n ↔
      X + Y + n ≤ (i + j + e) / c by omega, this, mul_add, mul_add]
    omega

/-- The coarse half is `0` or `1`. -/
theorem coarse_half {c : ℕ} (hc : 0 < c) (he : e = 0 ∨ e = 1) :
    (i + j + e) / c - i / c - j / c = 0 ∨ (i + j + e) / c - i / c - j / c = 1 := by
  have hc : (0 : ℤ) < c := by exact_mod_cast hc
  have h₁ := Int.emod_add_mul_ediv i c
  have h₂ := Int.emod_add_mul_ediv j c
  have h₃ := Int.emod_nonneg i hc.ne'
  have h₄ := Int.emod_nonneg j hc.ne'
  have h₅ := Int.emod_lt_of_pos i hc
  have h₆ := Int.emod_lt_of_pos j hc
  have lower : i / c + j / c ≤ (i + j + e) / c := by
    rw [Int.le_ediv_iff_mul_le hc]
    linarith [mul_comm (i / c + j / c) (c : ℤ), mul_add (c : ℤ) (i / c) (j / c),
      show 0 ≤ e by omega]
  have upper : (i + j + e) / c < i / c + j / c + 2 := by
    rw [Int.ediv_lt_iff_lt_mul hc]
    have : i % c + j % c + e < c * 2 := by omega
    linarith [mul_comm (i / c + j / c + 2) (c : ℤ), mul_add (c : ℤ) (i / c + j / c) 2,
      mul_add (c : ℤ) (i / c) (j / c)]
  omega

/-! ### The rhombus of side 65 -/

/-- The nine squares in the rectangle, as `(side, x, y)`. -/
def nine : List (ℕ × ℕ × ℕ) :=
  [(18, 0, 0), (15, 0, 18), (14, 18, 0), (10, 22, 14), (9, 23, 24), (8, 15, 25), (7, 15, 18),
    (4, 18, 14), (1, 22, 24)]

/-- The triangles, as halves of squares. -/
def pieces : List (Bool × ℕ × ℕ × ℕ) :=
  (true, 65, 0, 0) :: (false, 33, 32, 0) :: (false, 32, 0, 33) ::
    nine.flatMap fun s => [(false, s), (true, s)]

/-- The sides in the rhombus. -/
def sides : Finset ℕ := {1, 4, 7, 8, 9, 10, 14, 15, 18, 32, 33, 65}

/-- The lower left corner of the square whose half has side `a`. -/
def corner (a : ℕ) : ℕ × ℕ := ((pieces.find? fun t => t.2.1 == a).map fun t => t.2.2).getD (0, 0)

/-- The rhombus contains a triangle of side `a` that points down (if `d`) or up. -/
def IsPiece (d : Bool) (a : ℕ) : Prop := a ∈ sides ∧ if d then a ≠ 32 ∧ a ≠ 33 else a ≠ 65

instance (d : Bool) (a : ℕ) : Decidable (IsPiece d a) := by unfold IsPiece; infer_instance

/-- The piece `t` contains the cell. -/
def covers (e i j : ℕ) (t : Bool × ℕ × ℕ × ℕ) : Bool :=
  if t.1 then Nat.blt i (t.2.2.1 + t.2.1) && (Nat.blt j (t.2.2.2 + t.2.1) &&
    Nat.ble (t.2.2.1 + t.2.2.2 + t.2.1) (i + j + e))
  else Nat.ble t.2.2.1 i && (Nat.ble t.2.2.2 j &&
    Nat.blt (i + j + e) (t.2.2.1 + t.2.2.2 + t.2.1))

theorem covers_iff {e i j : ℕ} {t : Bool × ℕ × ℕ × ℕ} :
    covers e i j t = true ↔ HalfHas t.2.2.1 t.2.2.2 t.1 t.2.1 e i j := by
  obtain ⟨d, a, X, Y⟩ := t
  cases d <;> simp [covers, HalfHas, UpHas, DownHas, Nat.blt_eq] <;> omega

theorem cells : ((List.range 2).all fun e => (List.range 65).all fun i =>
    (List.range 65).all fun j => (pieces.filter (covers e i j)).length == 1) = true := by
  decide +kernel

theorem pieces_corner : ∀ t ∈ pieces, corner t.2.1 = t.2.2 ∧ IsPiece t.1 t.2.1 := by decide +kernel

theorem exists_piece : ∀ a ∈ sides, ∀ d, IsPiece d a → (d, a, corner a) ∈ pieces := by
  have h : ∀ d ∈ [false, true], ∀ a ∈ sides, IsPiece d a →
      ∃ t ∈ pieces, t = (d, a, corner a) := by decide +kernel
  intro a ha d hd
  obtain ⟨t, ht, rfl⟩ := h d (by cases d <;> simp) a ha hd
  exact ht

theorem corner_le : ∀ a ∈ sides, 1 ≤ a ∧ (corner a).1 + a ≤ 65 ∧ (corner a).2 + a ≤ 65 := by
  decide +kernel

/-- Every cell of the rhombus lies in exactly one piece. -/
theorem rhombus (he : e = 0 ∨ e = 1) (hi : 0 ≤ i ∧ i < 65) (hj : 0 ≤ j ∧ j < 65) :
    ∃! t : Bool × ℕ, IsPiece t.1 t.2 ∧
      HalfHas (corner t.2).1 (corner t.2).2 t.1 t.2 e i j := by
  lift e to ℕ using by omega
  lift i to ℕ using hi.1
  lift j to ℕ using hj.1
  have h₁ := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 cells e
    (List.mem_range.2 (by omega))) i (List.mem_range.2 (by omega))) j (List.mem_range.2 (by omega))
  obtain ⟨t, h₂⟩ := List.length_eq_one_iff.1 (beq_iff_eq.1 h₁)
  have mem : ∀ s, s ∈ pieces ∧ covers e i j s = true ↔ s = t := fun s => by
    rw [← List.mem_filter, h₂, List.mem_singleton]
  obtain ⟨ht, hc⟩ := (mem t).2 rfl
  obtain ⟨h₃, h₄⟩ := pieces_corner t ht
  refine ⟨(t.1, t.2.1), ⟨h₄, ?_⟩, fun s ⟨hs, hs'⟩ => ?_⟩
  · dsimp only
    rw [h₃]
    exact covers_iff.1 hc
  · have := (mem (s.1, s.2, corner s.2)).1 ⟨exists_piece s.2 hs.1 s.1 hs, covers_iff.2 hs'⟩
    rw [← this]

/-! ### Cutting a tiling by squares -/

/-- Let the products `c a` with `c ∈ C` and `a ∈ sides` determine `a`. Suppose that one square of
each side `n ≥ 1` tiles the plane, except the sides `c a` with `a ≠ 65`. Then the grid has a
tiling with one triangle of each side that points up, except the sides `65 c`, and one of each
side that points down, except the sides `32 c` and `33 c`. -/
theorem exists_grid {C : Set ℕ} (hC : ∀ c ∈ C, 0 < c)
    (inj : ∀ c ∈ C, ∀ c' ∈ C, ∀ a ∈ sides, ∀ a' ∈ sides, c * a = c' * a' → a = a') {x y : ℕ → ℤ}
    (h : ∀ u v : ℤ, ∃! n : ℕ, (1 ≤ n ∧ ∀ c ∈ C, ∀ a ∈ sides, a ≠ 65 → n ≠ c * a) ∧
      (x n ≤ u ∧ u < x n + n) ∧ (y n ≤ v ∧ v < y n + n)) :
    ∃ p q : ℕ → ℤ × ℤ, ∀ e i j : ℤ, e = 0 ∨ e = 1 → ∃! t : Bool × ℕ,
      if t.1 then (1 ≤ t.2 ∧ ∀ c ∈ C, t.2 ≠ c * 32 ∧ t.2 ≠ c * 33) ∧
        DownHas (q t.2).1 (q t.2).2 t.2 e i j
      else (1 ≤ t.2 ∧ ∀ c ∈ C, t.2 ≠ c * 65) ∧ UpHas (p t.2).1 (p t.2).2 t.2 e i j := by
  classical
  have mem65 : 65 ∈ sides := by decide
  -- the corner of the square whose halves have side `n`
  let pos : ℕ → ℤ × ℤ := fun n =>
    if h : ∃ s : ℕ × ℕ, s.1 ∈ C ∧ s.2 ∈ sides ∧ n = s.1 * s.2 then
      (x (h.choose.1 * 65) + h.choose.1 * (corner h.choose.2).1,
        y (h.choose.1 * 65) + h.choose.1 * (corner h.choose.2).2)
    else (x n, y n)
  have pos_mul : ∀ c ∈ C, ∀ a ∈ sides, pos (c * a) =
      (x (c * 65) + c * (corner a).1, y (c * 65) + c * (corner a).2) := by
    intro c hc a ha
    have hs : ∃ s : ℕ × ℕ, s.1 ∈ C ∧ s.2 ∈ sides ∧ c * a = s.1 * s.2 := ⟨(c, a), hc, ha, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hs.choose_spec
    have ea := inj c hc _ h₁ a ha _ h₂ h₃
    have ec : c = hs.choose.1 := by
      rw [← ea] at h₃
      exact Nat.eq_of_mul_eq_mul_right (corner_le a ha).1 h₃
    simp only [pos]
    rw [dite_eq_left hs, ← ea, ← ec]
  have pos_other : ∀ n, (¬∃ s : ℕ × ℕ, s.1 ∈ C ∧ s.2 ∈ sides ∧ n = s.1 * s.2) →
      pos n = (x n, y n) := fun n hn => dite_eq_right hn
  -- which triangles occur
  let Occurs : Bool × ℕ → Prop := fun t => 1 ≤ t.2 ∧
    if t.1 then ∀ c ∈ C, t.2 ≠ c * 32 ∧ t.2 ≠ c * 33 else ∀ c ∈ C, t.2 ≠ c * 65
  have occurs_mul : ∀ c ∈ C, ∀ a ∈ sides, ∀ d, Occurs (d, c * a) ↔ IsPiece d a := by
    intro c hc a ha d
    have ne : ∀ b ∈ sides, (∀ c' ∈ C, c * a ≠ c' * b) ↔ a ≠ b := fun b hb =>
      ⟨fun h e => h c hc (by rw [e]), fun h c' hc' e => h (inj c hc c' hc' a ha b hb e)⟩
    have pos : 1 ≤ c * a := Nat.mul_pos (hC c hc) (corner_le a ha).1
    cases d
    · simp only [Occurs, IsPiece, pos, ha, true_and, Bool.false_eq_true, ite_false]
      exact ne 65 mem65
    · simp only [Occurs, IsPiece, pos, ha, true_and, ite_true]
      rw [← ne 32 (by decide), ← ne 33 (by decide)]
      exact ⟨fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩,
        fun h c hc => ⟨h.1 c hc, h.2 c hc⟩⟩
  refine ⟨pos, fun n => ((pos n).1 + n, (pos n).2 + n), fun e i j he => ?_⟩
  suffices H : ∃! t : Bool × ℕ, Occurs t ∧ HalfHas (pos t.2).1 (pos t.2).2 t.1 t.2 e i j by
    refine (existsUnique_congr fun t => ?_).1 H
    obtain ⟨d, n⟩ := t
    cases d <;> simp [Occurs, HalfHas]
  obtain ⟨s, ⟨⟨hs, hsC⟩, hsij⟩, unique⟩ := h i j
  -- the triangles that contain the cell are parts of the square of side `s`
  have parent : ∀ t : Bool × ℕ, 1 ≤ t.2 → HalfHas (pos t.2).1 (pos t.2).2 t.1 t.2 e i j →
      (∃ c ∈ C, ∃ a ∈ sides, t.2 = c * a ∧ c * 65 = s) ∨
      (¬∃ r : ℕ × ℕ, r.1 ∈ C ∧ r.2 ∈ sides ∧ t.2 = r.1 * r.2) ∧ t.2 = s := by
    intro t ht hh
    have hm := hh.mem he
    by_cases hr : ∃ r : ℕ × ℕ, r.1 ∈ C ∧ r.2 ∈ sides ∧ t.2 = r.1 * r.2
    · obtain ⟨⟨c, a⟩, hc, ha, e₁⟩ := hr
      dsimp only at hc ha e₁
      refine .inl ⟨c, hc, a, ha, e₁, unique _ ⟨⟨Nat.mul_pos (hC c hc) (by norm_num),
        fun c' hc' a' ha' ne e₂ => ne (inj c hc c' hc' 65 mem65 a' ha' e₂).symm⟩, ?_⟩⟩
      rw [e₁, pos_mul c hc a ha] at hm
      obtain ⟨-, h₁, h₂⟩ := corner_le a ha
      have h₁ : c * (corner a).1 + c * a ≤ c * 65 := by
        rw [← mul_add]
        exact Nat.mul_le_mul_left c h₁
      have h₂ : c * (corner a).2 + c * a ≤ c * 65 := by
        rw [← mul_add]
        exact Nat.mul_le_mul_left c h₂
      zify at h₁ h₂
      push_cast at hm ⊢
      have h₃ : (0 : ℤ) ≤ c * (corner a).1 := by positivity
      have h₄ : (0 : ℤ) ≤ c * (corner a).2 := by positivity
      constructor <;> constructor <;> linarith [hm.1.1, hm.1.2, hm.2.1, hm.2.2]
    · refine .inr ⟨hr, unique _ ⟨⟨ht, fun c hc a ha _ e₁ => hr ⟨(c, a), hc, ha, e₁⟩⟩, ?_⟩⟩
      rwa [pos_other _ hr] at hm
  by_cases big : ∃ c ∈ C, c * 65 = s
  · -- a square that is cut like the rhombus
    obtain ⟨c, hc, rfl⟩ := big
    have c0 := hC c hc
    have cz : (0 : ℤ) < c := by exact_mod_cast c0
    push_cast at hsij
    have cell : ∀ a ∈ sides, ∀ d, HalfHas (pos (c * a)).1 (pos (c * a)).2 d (c * a) e i j ↔
        HalfHas (corner a).1 (corner a).2 d a ((i - x (c * 65) + (j - y (c * 65)) + e) / c -
          (i - x (c * 65)) / c - (j - y (c * 65)) / c) ((i - x (c * 65)) / c)
          ((j - y (c * 65)) / c) := fun a ha d => by
      rw [pos_mul c hc a ha, halfHas_shift, halfHas_scale c0]
    have coarse : ∀ u v : ℤ, u ≤ v → v < u + c * 65 → 0 ≤ (v - u) / c ∧ (v - u) / c < 65 :=
      fun u v h₁ h₂ => ⟨Int.ediv_nonneg (by linarith) cz.le,
        (Int.ediv_lt_iff_lt_mul cz).2 (by linarith)⟩
    obtain ⟨⟨d, a⟩, ⟨h₁, h₂⟩, h₃⟩ := rhombus (coarse_half c0 he)
      (coarse _ i hsij.1.1 hsij.1.2) (coarse _ j hsij.2.1 hsij.2.2)
    refine ⟨(d, c * a), ⟨(occurs_mul c hc a h₁.1 d).2 h₁, (cell a h₁.1 d).2 h₂⟩, ?_⟩
    rintro ⟨d', n⟩ ⟨ho, hh⟩
    obtain ⟨c', hc', a', ha', e₁, e₂⟩ | ⟨h₄, e₁⟩ := parent (d', n) ho.1 hh
    · obtain rfl : c' = c := Nat.eq_of_mul_eq_mul_right (by norm_num) e₂
      dsimp only at e₁ hh
      subst e₁
      have := h₃ (d', a') ⟨(occurs_mul c' hc a' ha' d').1 ho, (cell a' ha' d').1 hh⟩
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · exact absurd ⟨(c, 65), hc, mem65, e₁⟩ h₄
  · -- a square that is cut in two halves
    have other : ¬∃ r : ℕ × ℕ, r.1 ∈ C ∧ r.2 ∈ sides ∧ s = r.1 * r.2 := by
      rintro ⟨⟨c, a⟩, hc, ha, e₁⟩
      by_cases h65 : a = 65
      · exact big ⟨c, hc, by rw [e₁, ← h65]⟩
      · exact hsC c hc a ha h65 e₁
    have occ : ∀ d, Occurs (d, s) := fun d => by
      refine ⟨hs, ?_⟩
      cases d
      · exact fun c hc e₁ => big ⟨c, hc, e₁.symm⟩
      · exact fun c hc => ⟨hsC c hc 32 (by decide) (by norm_num),
          hsC c hc 33 (by decide) (by norm_num)⟩
    have half := halfHas_true_iff hsij he
    obtain ⟨d, hd, hd'⟩ : ∃ d, HalfHas (x s) (y s) d s e i j ∧
        ∀ d', HalfHas (x s) (y s) d' s e i j → d' = d := by
      by_cases h₁ : HalfHas (x s) (y s) false s e i j
      · refine ⟨false, h₁, fun d' h₂ => ?_⟩
        cases d'
        · rfl
        · exact absurd h₁ (half.1 h₂)
      · refine ⟨true, half.2 h₁, fun d' h₂ => ?_⟩
        cases d'
        · exact absurd h₂ h₁
        · rfl
    refine ⟨(d, s), ⟨occ d, by rw [pos_other s other]; exact hd⟩, ?_⟩
    rintro ⟨d', n⟩ ⟨ho, hh⟩
    obtain ⟨c, hc, -, -, -, e₂⟩ | ⟨-, e₁⟩ := parent (d', n) ho.1 hh
    · exact absurd ⟨c, hc, e₂⟩ big
    · dsimp only at e₁ hh
      subst e₁
      rw [pos_other n other] at hh
      rw [hd' d' hh]

end Triangles
