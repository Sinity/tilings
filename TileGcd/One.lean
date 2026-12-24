module

public import TileGcd.Search
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Kernel evaluation, second half

The search with at most nine edges, one of them the board itself, for a prime that
does not divide the side. The search is cut into 29 parts to bound the memory of the kernel.
-/

namespace TileGcd.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem parts_one : ∀ i < 29, part 9 true 8 29 i = true := by
  intro i hi
  interval_cases i <;> decide +kernel

end TileGcd.Search
