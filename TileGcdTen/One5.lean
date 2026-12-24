module

public import TileGcdTen.One4

/-!
# The search that contains the board, part 5 of 10

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.One

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a100 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-3, -1,
  2, 1, 1])]⟩⟩

theorem h100 : Checked 10 true a100 :=
  .run [] (by simp []) (by decide +kernel)

def a101 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 0], 4, ⟨0, [3, 2], [(1, [-2, -1,
  2, 1])]⟩⟩

theorem h101 : Checked 10 true a101 :=
  .run [] (by simp []) (by decide +kernel)

def a102 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-2, -1,
  2, 1])]⟩⟩

theorem h102 : Checked 10 true a102 :=
  .run [] (by simp []) (by decide +kernel)

def a103 : State :=
  ⟨1, 5, [(1, 4), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(1, [-2, -1, 2,
  1])]⟩⟩

theorem h103 : Checked 10 true a103 :=
  .run [] (by simp []) (by decide +kernel)

def a104 : State :=
  ⟨1, 4, [(1, 3), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(1, [-2, -1, 2,
  1])]⟩⟩

theorem h104 : Checked 10 true a104 :=
  .run [] (by simp []) (by decide +kernel)

def a105 : State :=
  ⟨1, 3, [(1, 2), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(1, [-2, -1, 2,
  1])]⟩⟩

theorem h105 : Checked 10 true a105 :=
  .run [] (by simp []) (by decide +kernel)

def a106 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 2], 4, ⟨0, [3, 2], []⟩⟩

theorem h106 : Checked 10 true a106 :=
  .run [] (by simp []) (by decide +kernel)

def a107 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h107 : Checked 10 true a107 :=
  .run [a99] (by simp [h99]) (by decide +kernel)

def a108 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(1, [-2, -1, 2, 1])]⟩⟩

theorem h108 : Checked 10 true a108 :=
  .run [a101, a102, a103, a104, a105] (by simp [h101, h102, h103, h104, h105]) (by decide +kernel)

def a109 : State :=
  ⟨2, 6, [(2, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 0, 1], 3, ⟨0, [3, 2], [(0, [-1, -1,
  2])]⟩⟩

theorem h109 : Checked 10 true a109 :=
  .run [] (by simp []) (by decide +kernel)

def a110 : State :=
  ⟨2, 3, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 0], 3, ⟨0, [3, 2], [(0, [-1, -1, 2])]⟩⟩

theorem h110 : Checked 10 true a110 :=
  .run [a109] (by simp [h109]) (by decide +kernel)

def a111 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  2])]⟩⟩

theorem h111 : Checked 10 true a111 :=
  .run [] (by simp []) (by decide +kernel)

def a112 : State :=
  ⟨1, 5, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 2])]⟩⟩

theorem h112 : Checked 10 true a112 :=
  .run [a111] (by simp [h111]) (by decide +kernel)

def a113 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1,
  2])]⟩⟩

theorem h113 : Checked 10 true a113 :=
  .run [] (by simp []) (by decide +kernel)

def a114 : State :=
  ⟨1, 4, [(1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2], 3, ⟨0, [3, 2], [(0, [-1, -1, 2])]⟩⟩

theorem h114 : Checked 10 true a114 :=
  .run [a113] (by simp [h113]) (by decide +kernel)

def a115 : State :=
  ⟨1, 5, [(1, 4), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1,
  2])]⟩⟩

theorem h115 : Checked 10 true a115 :=
  .run [] (by simp []) (by decide +kernel)

def a116 : State :=
  ⟨4, 6, [(4, 5), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 4], 5, ⟨0, [3, 2], [(0,
  [-1, -1, 2])]⟩⟩

theorem h116 : Checked 10 true a116 :=
  .run [] (by simp []) (by decide +kernel)

def a117 : State :=
  ⟨4, 6, [(4, 5), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 0], 4, ⟨0, [3, 2], [(0,
  [-1, -1, 2])]⟩⟩

theorem h117 : Checked 10 true a117 :=
  .run [] (by simp []) (by decide +kernel)

def a118 : State :=
  ⟨4, 6, [(4, 5), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 1], 4, ⟨0, [3, 2], [(0,
  [-1, -1, 2])]⟩⟩

theorem h118 : Checked 10 true a118 :=
  .run [] (by simp []) (by decide +kernel)

def a119 : State :=
  ⟨4, 6, [(4, 5), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 0, 3], 4, ⟨0, [3, 2], [(0,
  [-1, -1, 2])]⟩⟩

theorem h119 : Checked 10 true a119 :=
  .run [] (by simp []) (by decide +kernel)

def a120 : State :=
  ⟨4, 5, [(1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2], 3, ⟨0, [3, 2], [(0, [-1, -1,
  2])]⟩⟩

theorem h120 : Checked 10 true a120 :=
  .run [a119, a117, a118, a116] (by simp [h119, h117, h118, h116]) (by decide +kernel)

def a121 : State :=
  ⟨2, 3, [(1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2], 3, ⟨0, [3, 2], [(0, [-1, -1,
  2])]⟩⟩

theorem h121 : Checked 10 true a121 :=
  .run [a120] (by simp [h120]) (by decide +kernel)

def a122 : State :=
  ⟨1, 4, [(1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2], 3, ⟨0, [3, 2], [(0, [-1, -1, 2])]⟩⟩

theorem h122 : Checked 10 true a122 :=
  .run [a115] (by simp [h115]) (by decide +kernel)

def a123 : State :=
  ⟨1, 3, [(0, 3), (0, 2), (0, 1)], [0, 1, 2, 2], 3, ⟨0, [3, 2], [(0, [-1, -1, 2])]⟩⟩

theorem h123 : Checked 10 true a123 :=
  .run [a110, a112, a114] (by simp [h110, h112, h114]) (by decide +kernel)

def a124 : State :=
  ⟨1, 2, [(0, 3), (0, 2), (0, 1)], [0, 1, 2, 2], 3, ⟨0, [3, 2], [(0, [-1, -1, 2])]⟩⟩

theorem h124 : Checked 10 true a124 :=
  .run [a123, a122, a121] (by simp [h123, h122, h121]) (by decide +kernel)

end TileGcdTen.One
