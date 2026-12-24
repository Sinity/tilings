module

public import SquareTilings.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# The square of side 112 made of 21 different squares

A. J. W. Duijvestijn's perfect squared square, the example in the paper. `data` lists
the tiles as `(side, x, y)`; the kernel checks each of the `112 * 112` unit cells.
-/

@[expose] public section

namespace SquareTilings.Duijvestijn
open Finset

def data : List (ℕ × ℕ × ℕ) :=
  [(50, 0, 0), (35, 50, 0), (27, 85, 0), (8, 85, 27), (19, 93, 27), (15, 50, 35), (17, 65, 35),
    (11, 82, 35), (6, 82, 46), (24, 88, 46), (29, 0, 50), (25, 29, 50), (9, 54, 50), (2, 63, 50),
    (7, 63, 52), (18, 70, 52), (16, 54, 59), (42, 70, 70), (4, 29, 75), (37, 33, 75), (33, 0, 79)]

/-- The sides of the tiles. -/
def sides : Finset ℕ := (data.map fun t => t.1).toFinset

/-- Corner of the tile of side `n`. -/
def corner (n : ℕ) : ℕ × ℕ := ((data.find? fun t => t.1 == n).map fun t => t.2).getD (0, 0)

/-- The tile `t` contains the unit cell `(u, v)`. -/
def covers (u v : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble t.2.1 u && Nat.blt u (t.2.1 + t.1) && (Nat.ble t.2.2 v && Nat.blt v (t.2.2 + t.1))

theorem covers_iff {u v : ℕ} {t : ℕ × ℕ × ℕ} :
    covers u v t = true ↔ Covers t.2.1 t.2.2 t.1 u v := by
  simp [covers, Covers, Nat.blt_eq, and_assoc]

theorem cells : ((List.range 112).all fun u => (List.range 112).all fun v =>
    (data.filter (covers u v)).length == 1) = true := by decide +kernel

theorem corners : ∀ t ∈ data, corner t.1 = t.2 := by decide +kernel

theorem inside : ∀ t ∈ data, 1 ≤ t.1 ∧ t.2.1 + t.1 ≤ 112 ∧ t.2.2 + t.1 ≤ 112 := by
  decide +kernel

theorem card_sides : sides.card = 21 := by decide +kernel

/-- The square of side 112 is tiled by 21 different squares. -/
theorem tiling : TilesRect 112 112 sides ∧ sides.card = 21 := by
  refine ⟨⟨fun n => (corner n).1, fun n => (corner n).2, fun n hn => ?_, fun u v hu hv => ?_⟩,
    card_sides⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    simpa only [corners t ht] using inside t ht
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp cells u (List.mem_range.mpr hu)) v
      (List.mem_range.mpr hv)
    obtain ⟨t, h2⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp h1)
    have mem (s : ℕ × ℕ × ℕ) : s ∈ data ∧ covers u v s = true ↔ s = t := by
      rw [← List.mem_filter, h2, List.mem_singleton]
    obtain ⟨ht, hc⟩ := (mem t).mpr rfl
    refine ⟨t.1, ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ht), ?_⟩, ?_⟩
    · simpa only [corners t ht] using covers_iff.mp hc
    · rintro n ⟨hn, hcov⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
      simp only [corners s hs] at hcov
      rw [(mem s).mp ⟨hs, covers_iff.mpr hcov⟩]

end SquareTilings.Duijvestijn
