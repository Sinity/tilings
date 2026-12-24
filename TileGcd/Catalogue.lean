module

public import TileGcd.Deletion

@[expose] public section

/-!
# Squares with few nonmultiples of 5, 7 and 11

For each of these primes one square whose side is a multiple of `p` and one whose side is not.
They have the fewest nonmultiples of `p` in the catalogues searched by `computations/tile-gcd/probes/catalogue.py`; the
theorems say only that these numbers occur. The dissections are from Stuart Anderson's
catalogues of perfect squared squares at squaring.net.
-/

namespace TileGcd.Catalogue
open Finset SquareParity TileGcd

set_option maxRecDepth 8192

/-- The sides in a list of tiles `(side, x, y)`. -/
def sides (l : List (ℕ × ℕ × ℕ)) : Finset ℕ := (l.map Prod.fst).toFinset

/-- The corner of the tile of side `i`. -/
def corner (l : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := (l.lookup i).getD (0, 0)

/-- Some primitive perfect squared square has `k` nonmultiples of `p`; `p` divides its side if
and only if `d` is true. -/
def Occurs (p k : ℕ) (d : Bool) : Prop :=
  ∃ (n : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ), Rect n n S x y ∧ S.gcd id = 1 ∧
    (p ∣ n ↔ d = true) ∧ (nonmult p S).card = k

/-- Order 25, side 580, number 580B of the catalogue. -/
def five_dvd_tiles : List (ℕ × ℕ × ℕ) :=
  [(265,0,0), (173,265,0), (142,438,0), (54,438,142), (88,492,142), (112,265,173), (44,377,173),
   (17,421,173), (11,421,190), (6,432,190), (5,432,196), (21,437,196), (34,458,196),
   (16,421,201), (68,377,217), (13,445,217), (135,445,230), (145,0,265), (120,145,265),
   (100,265,285), (80,365,285), (215,365,365), (25,145,385), (195,170,385), (170,0,410)]

theorem five_dvd : Occurs 5 14 true := by
  refine ⟨580, sides five_dvd_tiles, fun i => (corner five_dvd_tiles i).1,
    fun i => (corner five_dvd_tiles i).2,
    ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩, ?_, by decide, ?_⟩
  all_goals decide +kernel

/-- Order 27, side 1009, number 1009A of the catalogue. -/
def five_not_dvd_tiles : List (ℕ × ℕ × ℕ) :=
  [(559,0,0), (450,559,0), (159,559,450), (291,718,450), (165,0,559), (100,165,559),
   (140,265,559), (104,405,559), (50,509,559), (54,509,609), (155,563,609), (65,165,659),
   (35,230,659), (57,405,663), (101,462,663), (30,230,694), (5,260,694), (25,260,699),
   (99,285,699), (21,384,699), (78,384,720), (285,0,724), (23,718,741), (268,741,741),
   (34,462,764), (245,496,764), (211,285,798)]

theorem five_not_dvd : Occurs 5 14 false := by
  refine ⟨1009, sides five_not_dvd_tiles, fun i => (corner five_not_dvd_tiles i).1,
    fun i => (corner five_not_dvd_tiles i).2,
    ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩, ?_, by decide, ?_⟩
  all_goals decide +kernel

/-- Order 26, side 812, number 812B of the catalogue. -/
def seven_dvd_tiles : List (ℕ × ℕ × ℕ) :=
  [(322,0,0), (220,322,0), (270,542,0), (109,322,220), (61,431,220), (50,492,220), (24,492,270),
   (55,516,270), (241,571,270), (48,431,281), (13,479,281), (37,479,294), (203,0,322),
   (119,203,322), (6,516,325), (49,522,325), (112,322,329), (45,434,329), (43,479,331),
   (137,434,374), (84,203,441), (147,287,441), (77,434,511), (301,511,511), (287,0,525),
   (224,287,588)]

theorem seven_dvd : Occurs 7 15 true := by
  refine ⟨812, sides seven_dvd_tiles, fun i => (corner seven_dvd_tiles i).1,
    fun i => (corner seven_dvd_tiles i).2,
    ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩, ?_, by decide, ?_⟩
  all_goals decide +kernel

/-- Order 31, side 2717, number 2717b of the catalogue. -/
def seven_not_dvd_tiles : List (ℕ × ℕ × ℕ) :=
  [(1079,0,0), (663,1079,0), (975,1742,0), (416,1079,663), (247,1495,663), (182,1495,910),
   (65,1677,910), (117,1677,975), (923,1794,975), (623,0,1079), (560,623,1079), (312,1183,1079),
   (299,1495,1092), (611,1183,1391), (63,623,1639), (497,686,1639), (413,0,1702),
   (273,413,1702), (104,1794,1898), (819,1898,1898), (140,413,1975), (56,553,1975),
   (77,609,1975), (715,1183,2002), (35,553,2031), (21,588,2031), (14,588,2052), (84,602,2052),
   (49,553,2066), (602,0,2115), (581,602,2136)]

theorem seven_not_dvd : Occurs 7 13 false := by
  refine ⟨2717, sides seven_not_dvd_tiles, fun i => (corner seven_not_dvd_tiles i).1,
    fun i => (corner seven_not_dvd_tiles i).2,
    ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩, ?_, by decide, ?_⟩
  all_goals decide +kernel

/-- Order 27, side 440, number 440a of the catalogue. -/
def eleven_dvd_tiles : List (ℕ × ℕ × ℕ) :=
  [(253,0,0), (187,253,0), (77,253,187), (110,330,187), (106,0,253), (70,106,253), (66,176,253),
   (11,242,253), (55,242,264), (33,297,264), (143,297,297), (121,176,319), (36,106,323),
   (16,142,323), (18,158,323), (14,142,339), (2,156,339), (20,156,341), (6,142,353),
   (8,148,353), (81,0,359), (37,81,359), (30,118,359), (28,148,361), (7,118,389), (51,125,389),
   (44,81,396)]

theorem eleven_dvd : Occurs 11 16 true := by
  refine ⟨440, sides eleven_dvd_tiles, fun i => (corner eleven_dvd_tiles i).1,
    fun i => (corner eleven_dvd_tiles i).2,
    ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩, ?_, by decide, ?_⟩
  all_goals decide +kernel

/-- Order 32, side 3213, number 3213b of the catalogue. -/
def eleven_not_dvd_tiles : List (ℕ × ℕ × ℕ) :=
  [(1728,0,0), (946,1728,0), (539,2674,0), (286,2674,539), (253,2960,539), (33,2960,792),
   (220,2993,792), (132,2674,825), (187,2806,825), (935,1728,946), (11,2663,946),
   (143,2663,957), (88,2806,1012), (319,2894,1012), (231,2663,1100), (550,2663,1331),
   (630,0,1728), (234,630,1728), (252,864,1728), (459,1116,1728), (153,1575,1728),
   (306,1575,1881), (1332,1881,1881), (171,630,1962), (63,801,1962), (45,864,1980),
   (207,909,1980), (108,801,2025), (225,630,2133), (54,855,2133), (1026,855,2187), (855,0,2358)]

theorem eleven_not_dvd : Occurs 11 17 false := by
  refine ⟨3213, sides eleven_not_dvd_tiles, fun i => (corner eleven_not_dvd_tiles i).1,
    fun i => (corner eleven_not_dvd_tiles i).2,
    ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩, ?_, by decide, ?_⟩
  all_goals decide +kernel

end TileGcd.Catalogue
