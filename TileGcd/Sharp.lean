module

public import TileGcd.Nine

@[expose] public section

/-!
# The bounds nine and ten for the prime three are attained

Two perfect squared squares from Anderson's catalogues (squaring.net): order 29,
side 1026, and order 24, side 316. Deleting the nine, respectively ten, tiles whose
sides are not multiples of three turns the gcd of the sides from one into three.
The last example is a 195 by 141 rectangle with nine nonmultiples of three.
-/

namespace TileGcd.Witness
open Finset SquareParity TileGcd

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sides_s1026 : Finset ℕ :=
  {540, 486, 201, 285, 276, 264, 117, 84, 114, 255, 78, 222, 81, 210, 66, 144,
    71, 72, 52, 19, 33, 70, 1, 5, 14, 69, 4, 9, 56}

def corner_s1026 (i : ℕ) : ℕ × ℕ :=
  if i = 540 then (0, 0) else
  if i = 486 then (540, 0) else
  if i = 201 then (540, 486) else
  if i = 285 then (741, 486) else
  if i = 276 then (0, 540) else
  if i = 264 then (276, 540) else
  if i = 117 then (540, 687) else
  if i = 84 then (657, 687) else
  if i = 114 then (657, 771) else
  if i = 255 then (771, 771) else
  if i = 78 then (276, 804) else
  if i = 222 then (354, 804) else
  if i = 81 then (576, 804) else
  if i = 210 then (0, 816) else
  if i = 66 then (210, 816) else
  if i = 144 then (210, 882) else
  if i = 71 then (576, 885) else
  if i = 72 then (647, 885) else
  if i = 52 then (719, 885) else
  if i = 19 then (719, 937) else
  if i = 33 then (738, 937) else
  if i = 70 then (576, 956) else
  if i = 1 then (646, 956) else
  if i = 5 then (719, 956) else
  if i = 14 then (724, 956) else
  if i = 69 then (646, 957) else
  if i = 4 then (715, 957) else
  if i = 9 then (715, 961) else
  if i = 56 then (715, 970) else
  (0, 0)

theorem tiling_s1026 : Rect 1026 1026 sides_s1026 (fun i => (corner_s1026 i).1)
    (fun i => (corner_s1026 i).2) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

/-- Nine deletions can triple the gcd: a square of order 29 whose side is
divisible by three, with exactly the nine listed sides not divisible by three. -/
theorem nine_deletions_change : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 1026 1026 S x y ∧ S.card = 29 ∧ S.gcd id = 1 ∧
      nonmult 3 S = {1, 4, 5, 14, 19, 52, 56, 70, 71} ∧ (nonmult 3 S).card = 9 ∧
      (S \ nonmult 3 S).gcd id = 3 :=
  ⟨sides_s1026, _, _, tiling_s1026,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

def sides_s316 : Finset ℕ :=
  {172, 144, 65, 79, 78, 57, 37, 36, 52, 14, 93, 33, 24, 23, 13, 66, 12, 9, 15, 10, 3, 55, 54, 48}

def corner_s316 (i : ℕ) : ℕ × ℕ :=
  if i = 172 then (0, 0) else
  if i = 144 then (172, 0) else
  if i = 65 then (172, 144) else
  if i = 79 then (237, 144) else
  if i = 78 then (0, 172) else
  if i = 57 then (78, 172) else
  if i = 37 then (135, 172) else
  if i = 36 then (135, 209) else
  if i = 52 then (171, 209) else
  if i = 14 then (223, 209) else
  if i = 93 then (223, 223) else
  if i = 33 then (78, 229) else
  if i = 24 then (111, 229) else
  if i = 23 then (135, 245) else
  if i = 13 then (158, 245) else
  if i = 66 then (0, 250) else
  if i = 12 then (66, 250) else
  if i = 9 then (111, 253) else
  if i = 15 then (120, 253) else
  if i = 10 then (158, 258) else
  if i = 3 then (168, 258) else
  if i = 55 then (168, 261) else
  if i = 54 then (66, 262) else
  if i = 48 then (120, 268) else
  (0, 0)

theorem tiling_s316 : Rect 316 316 sides_s316 (fun i => (corner_s316 i).1)
    (fun i => (corner_s316 i).2) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

/-- Ten deletions can triple the gcd: a square of order 24 whose side is not
divisible by three, with exactly the ten listed sides not divisible by three. -/
theorem ten_deletions_change : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 316 316 S x y ∧ S.card = 24 ∧ S.gcd id = 1 ∧
      nonmult 3 S = {10, 13, 14, 23, 37, 52, 55, 65, 79, 172} ∧ (nonmult 3 S).card = 10 ∧
      (S \ nonmult 3 S).gcd id = 3 :=
  ⟨sides_s316, _, _, tiling_s316,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-! The 195 × 141 rectangle in the corner of the side 1026 square. -/

def sides_r195 : Finset ℕ :=
  {71, 72, 52, 19, 33, 70, 1, 5, 14, 69, 4, 9, 56}

def corner_r195 (i : ℕ) : ℕ × ℕ :=
  if i = 71 then (0, 0) else
  if i = 72 then (71, 0) else
  if i = 52 then (143, 0) else
  if i = 19 then (143, 52) else
  if i = 33 then (162, 52) else
  if i = 70 then (0, 71) else
  if i = 1 then (70, 71) else
  if i = 5 then (143, 71) else
  if i = 14 then (148, 71) else
  if i = 69 then (70, 72) else
  if i = 4 then (139, 72) else
  if i = 9 then (139, 76) else
  if i = 56 then (139, 85) else
  (0, 0)

theorem rect_r195 : Rect 195 141 sides_r195 (fun i => (corner_r195 i).1)
    (fun i => (corner_r195 i).2) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

/-- A primitive 195 × 141 rectangle of order 13; three divides both sides of the
board, and exactly nine tiles have sides not divisible by three. So
`nine_nonmult_of_dvd` is sharp for `p = 3`. -/
theorem nine_rect : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 195 141 S x y ∧ S.card = 13 ∧ S.gcd id = 1 ∧
      nonmult 3 S = {1, 4, 5, 14, 19, 52, 56, 70, 71} ∧ (nonmult 3 S).card = 9 :=
  ⟨sides_r195, _, _, rect_r195,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end TileGcd.Witness
