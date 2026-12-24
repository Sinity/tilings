module

public import Mathlib.Data.Int.Notation
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A region in which `1, …, 18` stay connected

94 different squares, among them those of sides `1, …, 18`, fill a rectangle without three corner
pieces exactly, and each of the squares `2, …, 18` shares a segment with a smaller one.
`ConnectedPlane` completes this region to a tiling of the plane with one square of each side.
-/

@[expose] public section

namespace ConnectedSquares

/-- The squares as `(side, x, y)`, with lower left corner `(x, y)`. -/
def core : List (ℕ × ℤ × ℤ) :=
  [(1, 0, 0), (2, 1, 0), (3, 0, -3), (4, -4, -3), (5, -9, -4), (6, -10, -10), (7, -4, -10),
   (8, -10, -18), (9, -11, -27), (10, -9, 1), (11, -10, 11), (12, 3, -10), (13, -24, -31),
   (14, -24, -18), (15, -24, -4), (16, -40, -5), (17, -2, -27), (18, -29, -49), (26, -50, -31),
   (30, -40, 11), (20, 1, 2), (29, 15, -27), (31, -10, 22), (22, -11, -49), (21, -50, -52),
   (40, -29, -89), (46, -86, -5), (47, -97, -52), (51, 21, 2), (33, 11, -60), (62, 44, -60),
   (39, -125, -5), (28, -125, -33), (37, -66, -89), (19, -116, -52), (50, -116, -102),
   (76, -86, 41), (67, -192, -33), (106, -192, 34), (23, -86, 117), (53, -63, 117), (82, -10, 53),
   (35, -10, 135), (69, -185, -102), (88, -63, 170), (118, -181, 140), (77, -66, -166),
   (64, -130, -166), (55, -185, -157), (34, 72, 2), (124, -309, -157), (99, 72, 36),
   (65, 106, -29), (173, -365, -33), (184, -365, 140), (66, -181, 258), (140, -115, 258),
   (95, 11, -155), (146, 25, 135), (56, -365, -89), (68, -377, -157), (141, -130, -307),
   (126, 106, -155), (61, 171, -29), (247, -377, -404), (97, -130, -404), (74, -189, 324),
   (44, -33, -351), (117, 25, 281), (176, -365, 324), (196, 11, -351), (25, 207, -180),
   (249, 171, 32), (188, 232, -156), (24, 232, -180), (49, 207, -229), (73, 256, -229),
   (122, 207, -351), (437, 420, -156), (102, -189, 398), (278, -365, 500), (229, -87, 398),
   (151, -87, 627), (78, 64, 627), (424, 142, 281), (429, -365, 778), (502, 64, 705),
   (1296, -1661, -89), (315, -692, -404), (291, 566, 281), (728, 857, -156), (2227, -1661, 1207),
   (1019, 566, 572), (3523, -5184, -89)]

/-- The sides are different, and `1, …, 18` occur. -/
theorem core_sides : (core.map (·.1)).Nodup ∧ ∀ n ∈ List.range' 1 18, n ∈ core.map (·.1) := by
  decide +kernel

/-- Any two of the squares are separated by a horizontal or vertical line. -/
theorem core_apart : ∀ p ∈ core, ∀ q ∈ core, p.1 ≠ q.1 →
    p.2.1 + p.1 ≤ q.2.1 ∨ q.2.1 + q.1 ≤ p.2.1 ∨ p.2.2 + p.1 ≤ q.2.2 ∨ q.2.2 + q.1 ≤ p.2.2 := by
  decide +kernel

/-- The squares lie in the rectangle `[-5184, 1585] × [-404, 3434]` and outside three of its
corners: a rectangle at the lower left, two steps at the lower right and a rectangle at the upper
right. -/
theorem core_mem : ∀ q ∈ core, (-5184 ≤ q.2.1 ∧ q.2.1 + q.1 ≤ 1585) ∧
    (-404 ≤ q.2.2 ∧ q.2.2 + q.1 ≤ 3434) ∧ (-692 ≤ q.2.1 ∨ -89 ≤ q.2.2) ∧
    (q.2.1 + q.1 ≤ -33 ∨ -351 ≤ q.2.2) ∧ (q.2.1 + q.1 ≤ 329 ∨ -156 ≤ q.2.2) ∧
    (q.2.1 + q.1 ≤ 566 ∨ q.2.2 + q.1 ≤ 1591) := by
  decide +kernel

/-- Their total area is the area of this region, so they fill it. -/
theorem core_area : (core.map fun q => q.1 * q.1).sum =
    6769 * 3838 - (4492 * 315 + 1618 * 53 + 1256 * 195 + 1019 * 1843) := by
  decide +kernel

/-- Each of the squares `2, …, 18` shares a segment of positive length with a smaller one. -/
theorem core_connected : ∀ p ∈ core, 2 ≤ p.1 → p.1 ≤ 18 → ∃ q ∈ core, q.1 < p.1 ∧
    ((p.2.1 + p.1 = q.2.1 ∨ q.2.1 + q.1 = p.2.1) ∧
        max p.2.2 q.2.2 < min (p.2.2 + p.1) (q.2.2 + q.1) ∨
      (p.2.2 + p.1 = q.2.2 ∨ q.2.2 + q.1 = p.2.2) ∧
        max p.2.1 q.2.1 < min (p.2.1 + p.1) (q.2.1 + q.1)) := by
  decide +kernel

end ConnectedSquares
