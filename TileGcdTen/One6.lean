module

public import TileGcdTen.One5

/-!
# The search that contains the board, part 6 of 10

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.One

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a125 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 1], 3, ⟨0, [3, 2], []⟩⟩

theorem h125 : Checked 10 true a125 :=
  .run [a94] (by simp [h94]) (by decide +kernel)

def a126 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h126 : Checked 10 true a126 :=
  .run [a98, a106, a107, a100, a108] (by simp [h98, h106, h107, h100, h108]) (by decide +kernel)

def a127 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1, 2], 4, ⟨0, [3, 2], [(3, [-3, 0,
  2, 1])]⟩⟩

theorem h127 : Checked 10 true a127 :=
  .run [] (by simp []) (by decide +kernel)

def a128 : State :=
  ⟨1, 3, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1, 3], 4, ⟨0, [3, 2], [(2, [-3, 0,
  1, 2])]⟩⟩

theorem h128 : Checked 10 true a128 :=
  .run [] (by simp []) (by decide +kernel)

def a129 : State :=
  ⟨2, 5, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1, 0], 4, ⟨0, [3, 2], [(2, [-2, 0,
  1, 1])]⟩⟩

theorem h129 : Checked 10 true a129 :=
  .run [] (by simp []) (by decide +kernel)

def a130 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1, 0], 4, ⟨0, [3, 2], [(2, [-2, 0,
  1, 1])]⟩⟩

theorem h130 : Checked 10 true a130 :=
  .run [a129] (by simp [h129]) (by decide +kernel)

def a131 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1, 4], 5, ⟨0, [3, 2], [(2, [-2, 0,
  1, 1])]⟩⟩

theorem h131 : Checked 10 true a131 :=
  .run [] (by simp []) (by decide +kernel)

def a132 : State :=
  ⟨1, 6, [(1, 5), (1, 3), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1, 4], 5, ⟨0, [3, 2], [(2,
  [-2, 0, 1, 1])]⟩⟩

theorem h132 : Checked 10 true a132 :=
  .run [] (by simp []) (by decide +kernel)

def a133 : State :=
  ⟨1, 4, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1], 4, ⟨0, [3, 2], [(2, [-2, 0, 1, 1])]⟩⟩

theorem h133 : Checked 10 true a133 :=
  .run [a130, a131] (by simp [h130, h131]) (by decide +kernel)

def a134 : State :=
  ⟨1, 4, [(1, 2), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1], 4, ⟨0, [3, 2], [(2, [-2, 0, 1,
  1])]⟩⟩

theorem h134 : Checked 10 true a134 :=
  .run [] (by simp []) (by decide +kernel)

def a135 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1], 4, ⟨0, [3, 2], [(2, [-2, 0, 1, 1])]⟩⟩

theorem h135 : Checked 10 true a135 :=
  .run [a133, a132, a134] (by simp [h133, h132, h134]) (by decide +kernel)

def a136 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1, 4], 5, ⟨0, [3, 2], []⟩⟩

theorem h136 : Checked 10 true a136 :=
  .run [] (by simp []) (by decide +kernel)

def a137 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h137 : Checked 10 true a137 :=
  .run [a128] (by simp [h128]) (by decide +kernel)

def a138 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 1], 4, ⟨0, [3, 2], [(3, [-3, 0,
  2, 1])]⟩⟩

theorem h138 : Checked 10 true a138 :=
  .run [] (by simp []) (by decide +kernel)

def a139 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 3], 4, ⟨0, [3, 2], [(1, [-3, -1,
  2, 2])]⟩⟩

theorem h139 : Checked 10 true a139 :=
  .run [] (by simp []) (by decide +kernel)

def a140 : State :=
  ⟨1, 3, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 4], 5, ⟨0, [3, 2], [(1, [-3, -1,
  2, 1, 1])]⟩⟩

theorem h140 : Checked 10 true a140 :=
  .run [] (by simp []) (by decide +kernel)

def a141 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 0], 4, ⟨0, [3, 2], [(1, [-2, -1,
  2, 1])]⟩⟩

theorem h141 : Checked 10 true a141 :=
  .run [] (by simp []) (by decide +kernel)

def a142 : State :=
  ⟨1, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(1, [-2, -1, 2, 1])]⟩⟩

theorem h142 : Checked 10 true a142 :=
  .run [a141] (by simp [h141]) (by decide +kernel)

def a143 : State :=
  ⟨1, 5, [(1, 3), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(1, [-2, -1, 2,
  1])]⟩⟩

theorem h143 : Checked 10 true a143 :=
  .run [] (by simp []) (by decide +kernel)

def a144 : State :=
  ⟨1, 3, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(1, [-2, -1, 2, 1])]⟩⟩

theorem h144 : Checked 10 true a144 :=
  .run [a142, a143] (by simp [h142, h143]) (by decide +kernel)

def a145 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 2], 4, ⟨0, [3, 2], []⟩⟩

theorem h145 : Checked 10 true a145 :=
  .run [] (by simp []) (by decide +kernel)

def a146 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(1, [-2, -1, 2, 1])]⟩⟩

theorem h146 : Checked 10 true a146 :=
  .run [a144] (by simp [h144]) (by decide +kernel)

def a147 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 4], 5, ⟨0, [3, 2], []⟩⟩

theorem h147 : Checked 10 true a147 :=
  .run [a140] (by simp [h140]) (by decide +kernel)

def a148 : State :=
  ⟨1, 3, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 1], 4, ⟨0, [3, 2], [(2, [-3, 0,
  1, 2])]⟩⟩

theorem h148 : Checked 10 true a148 :=
  .run [] (by simp []) (by decide +kernel)

def a149 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 2], 4, ⟨0, [3, 2], [(1, [-3, -1,
  2, 2])]⟩⟩

theorem h149 : Checked 10 true a149 :=
  .run [] (by simp []) (by decide +kernel)

end TileGcdTen.One
