module

public import TileGcd.Witness
public import TileGcd.Sharp

@[expose] public section

/-!
# The numbers in the figures

The signed sums at each height of the `195 × 141` rectangle, its place in the square of side 1026,
and four tiles around the largest odd tile of the square of side 110.
-/

namespace TileGcd.Witness
open Finset TileGcd

set_option maxRecDepth 8192

/-- The `195 × 141` rectangle of `nine_rect`, height by height. The table lists, for each height
where one of the nine sides not divisible by three begins or ends, the sides that end there minus
the sides that begin there. -/
theorem level_sums : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 195 141 S x y ∧ nonmult 3 S = {1, 4, 5, 14, 19, 52, 56, 70, 71} ∧
      (∀ i ∈ nonmult 3 S, y i ∈ [0, 52, 71, 72, 76, 85, 141] ∧
        y i + i ∈ [0, 52, 71, 72, 76, 85, 141]) ∧
      ∀ e ∈ [(0, -123), (52, 33), (71, 0), (72, -3), (76, 9), (85, -42), (141, (126 : ℤ))],
        ∑ i ∈ nonmult 3 S, ((if y i + i = e.1 then (i : ℤ) else 0) -
          if y i = e.1 then (i : ℤ) else 0) = e.2 :=
  ⟨sides_r195, _, _, rect_r195, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The square of side 1026 of `nine_deletions_change` contains the `195 × 141` rectangle, with
its lower left corner at `(576, 885)`; the sides of the other sixteen tiles are multiples of
three. -/
theorem surrounded : ∃ (S T : Finset ℕ) (x y x' y' : ℕ → ℕ),
    Rect 1026 1026 S x y ∧ Rect 195 141 T x' y' ∧ T ⊆ S ∧ (S \ T).card = 16 ∧
      nonmult 3 T = {1, 4, 5, 14, 19, 52, 56, 70, 71} ∧ (∀ i ∈ S \ T, 3 ∣ i) ∧
      ∀ i ∈ T, x i = 576 + x' i ∧ y i = 885 + y' i :=
  ⟨sides_s1026, sides_r195, _, _, _, _, tiling_s1026, rect_r195, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Four witnesses in the square of side 110 of `eight_deletions_change`. The tile of side 27 is
the largest odd tile, with its lower left corner at `(83, 50)`. The odd tiles of sides 21, 15, 23
and 7 meet its first and last column and its first and last row. -/
theorem four_witnesses : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 110 110 S x y ∧ S.card = 22 ∧ (∀ i ∈ S, ¬ 2 ∣ i → i ≤ 27) ∧ {27, 21, 15, 23, 7} ⊆ S ∧
      x 27 = 83 ∧ y 27 = 50 ∧ (x 21 ≤ 83 ∧ 83 < x 21 + 21) ∧ (x 15 ≤ 109 ∧ 109 < x 15 + 15) ∧
      (y 23 ≤ 50 ∧ 50 < y 23 + 23) ∧ (y 7 ≤ 76 ∧ 76 < y 7 + 7) :=
  ⟨sides_s110, _, _, rect_s110, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end TileGcd.Witness
