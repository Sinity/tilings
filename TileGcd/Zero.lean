module

public import TileGcd.Search
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Kernel evaluation, first half

The search with at most eight edges, for a prime that divides the side of the
board. The search is cut into 17 parts to bound the memory of the kernel.
-/

namespace TileGcd.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem parts_zero : ∀ i < 17, part 8 false 8 17 i = true := by
  intro i hi
  interval_cases i <;> decide +kernel

end TileGcd.Search
