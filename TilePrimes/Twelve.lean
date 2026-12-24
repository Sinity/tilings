module

public import TilePrimes.Boards
public import TileGcd.Four

@[expose] public section

/-!
# Twelve sides that are not multiples of four

A perfect squared `1040 × 1048` rectangle of order 18, checked by kernel evaluation of
containment, separation and area. With `exists_square` it gives a primitive perfect squared
square with side divisible by `4` and twelve sides not divisible by `4`. There are always at
least ten such sides (`ten_nonmult_four`), so the least number is ten, eleven or twelve.
-/

namespace TileGcd.Witness
open Finset

set_option maxRecDepth 8192

def sides_r1040 : Finset ℕ :=
  {563, 477, 92, 112, 273, 485, 78, 72, 20, 132, 150, 70, 33, 29, 4, 298, 37, 257}

def corner_r1040 (i : ℕ) : ℕ × ℕ :=
  if i = 563 then (0, 0) else
  if i = 477 then (563, 0) else
  if i = 92 then (563, 477) else
  if i = 112 then (655, 477) else
  if i = 273 then (767, 477) else
  if i = 485 then (0, 563) else
  if i = 78 then (485, 563) else
  if i = 72 then (563, 569) else
  if i = 20 then (635, 569) else
  if i = 132 then (635, 589) else
  if i = 150 then (485, 641) else
  if i = 70 then (635, 721) else
  if i = 33 then (705, 721) else
  if i = 29 then (738, 721) else
  if i = 4 then (738, 750) else
  if i = 298 then (742, 750) else
  if i = 37 then (705, 754) else
  if i = 257 then (485, 791) else
  (0, 0)

theorem rect_r1040 : Rect 1040 1048 sides_r1040 (fun i => (corner_r1040 i).1)
    (fun i => (corner_r1040 i).2) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

/-- A primitive perfect squared rectangle of order 18 with both sides divisible by four and with
exactly the twelve listed sides not divisible by four. -/
theorem twelve_four_rect : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 1040 1048 S x y ∧ S.card = 18 ∧ S.gcd id = 1 ∧
      nonmult 4 S = {29, 33, 37, 70, 78, 150, 257, 273, 298, 477, 485, 563} ∧
      (nonmult 4 S).card = 12 :=
  ⟨sides_r1040, _, _, rect_r1040, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- Some primitive perfect squared square with side divisible by four has exactly twelve sides
not divisible by four. -/
theorem twelve_four_square : ∃ (n : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect n n S x y ∧ S.gcd id = 1 ∧ 4 ∣ n ∧ (nonmult 4 S).card = 12 := by
  obtain ⟨S, x, y, h, -, hg, -, hc⟩ := twelve_four_rect
  obtain ⟨n, S', x', y', h', hg', hn, -, e⟩ := exists_square h hg (m := 4) (by decide) (by decide)
  exact ⟨n, S', x', y', h', hg', hn, by rw [e, hc]⟩

end TileGcd.Witness

namespace TileGcd

/-- The least number of sides not divisible by four, in the primitive perfect squared squares with
side divisible by four and in the primitive perfect squared rectangles with both sides divisible
by four, is the same number, and it is ten, eleven or twelve. -/
theorem least_nonmult_four : ∃ k, IsLeast (squareCounts 4) k ∧ IsLeast (rectCounts 4) k ∧
    10 ≤ k ∧ k ≤ 12 := by
  obtain ⟨k, h1, h2⟩ := least_nonmult (m := 4) (by norm_num)
  obtain ⟨n, S, x, y, h, hg, hn, hk⟩ := h1.1
  exact ⟨k, h1, h2, hk ▸ ten_nonmult_four h hg hn hn, h1.2 Witness.twelve_four_square⟩

end TileGcd
