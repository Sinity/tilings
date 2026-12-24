module

public import TileGcd.Small
import Mathlib.Tactic

@[expose] public section

/-!
# Nine odd sides, with the order

The square of `TileGcd.Witness.nine_odd`, stated with its number of tiles.
-/

namespace TileGcd.Witness
open Finset

set_option maxRecDepth 8192

def sides_s139 : Finset ℕ :=
  {80, 59, 21, 38, 26, 19, 15, 14, 27, 1, 13, 16, 18, 20, 7, 12, 33, 32, 8, 28, 24, 2, 22}

def corner_s139 (i : ℕ) : ℕ × ℕ :=
  if i = 80 then (0, 0) else
  if i = 59 then (80, 0) else
  if i = 21 then (80, 59) else
  if i = 38 then (101, 59) else
  if i = 26 then (0, 80) else
  if i = 19 then (26, 80) else
  if i = 15 then (45, 80) else
  if i = 14 then (60, 80) else
  if i = 27 then (74, 80) else
  if i = 1 then (60, 94) else
  if i = 13 then (61, 94) else
  if i = 16 then (45, 95) else
  if i = 18 then (101, 97) else
  if i = 20 then (119, 97) else
  if i = 7 then (26, 99) else
  if i = 12 then (33, 99) else
  if i = 33 then (0, 106) else
  if i = 32 then (61, 107) else
  if i = 8 then (93, 107) else
  if i = 28 then (33, 111) else
  if i = 24 then (93, 115) else
  if i = 2 then (117, 115) else
  if i = 22 then (117, 117) else
  (0, 0)

/-- A primitive perfect squared square of side 139 and order 23 with exactly nine odd sides. -/
theorem nine_odd_order : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 139 139 S x y ∧ S.card = 23 ∧ S.gcd id = 1 ∧ (nonmult 2 S).card = 9 := by
  refine ⟨sides_s139, fun i => (corner_s139 i).1, fun i => (corner_s139 i).2,
    ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals decide +kernel

end TileGcd.Witness
