module

public import TileGcdTen.One3

/-!
# The search that contains the board, part 4 of 10

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.One

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a75 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 1, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h75 : Checked 10 true a75 :=
  .run [] (by simp []) (by decide +kernel)

def a76 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 1, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h76 : Checked 10 true a76 :=
  .run [] (by simp []) (by decide +kernel)

def a77 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 2, 3], 4, ⟨0, [3, 2], [(3, [-3, 0,
  2, 1])]⟩⟩

theorem h77 : Checked 10 true a77 :=
  .run [] (by simp []) (by decide +kernel)

def a78 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 2], 4, ⟨0, [3, 2], [(3, [-3, 0,
  2, 1])]⟩⟩

theorem h78 : Checked 10 true a78 :=
  .run [] (by simp []) (by decide +kernel)

def a79 : State :=
  ⟨1, 5, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 3], 4, ⟨0, [3, 2], [(2, [-3, 0,
  1, 2])]⟩⟩

theorem h79 : Checked 10 true a79 :=
  .run [] (by simp []) (by decide +kernel)

def a80 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 3], 4, ⟨0, [3, 2], [(2, [-3, 0,
  1, 2])]⟩⟩

theorem h80 : Checked 10 true a80 :=
  .run [a79] (by simp [h79]) (by decide +kernel)

def a81 : State :=
  ⟨2, 5, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 0], 4, ⟨0, [3, 2], [(2, [-2, 0,
  1, 1])]⟩⟩

theorem h81 : Checked 10 true a81 :=
  .run [] (by simp []) (by decide +kernel)

def a82 : State :=
  ⟨2, 4, [(2, 3), (1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 0], 4, ⟨0, [3, 2], [(2,
  [-2, 0, 1, 1])]⟩⟩

theorem h82 : Checked 10 true a82 :=
  .run [] (by simp []) (by decide +kernel)

def a83 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 4], 5, ⟨0, [3, 2], [(2, [-2, 0,
  1, 1])]⟩⟩

theorem h83 : Checked 10 true a83 :=
  .run [] (by simp []) (by decide +kernel)

def a84 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 3], 4, ⟨0, [3, 2], [(2, [-2, 0,
  1, 1])]⟩⟩

theorem h84 : Checked 10 true a84 :=
  .run [] (by simp []) (by decide +kernel)

def a85 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 3], 4, ⟨0, [3, 2], [(2,
  [-2, 0, 1, 1])]⟩⟩

theorem h85 : Checked 10 true a85 :=
  .run [] (by simp []) (by decide +kernel)

def a86 : State :=
  ⟨1, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3], 4, ⟨0, [3, 2], [(2, [-2, 0, 1, 1])]⟩⟩

theorem h86 : Checked 10 true a86 :=
  .run [a81, a82, a84, a83] (by simp [h81, h82, h84, h83]) (by decide +kernel)

def a87 : State :=
  ⟨1, 5, [(1, 2), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3], 4, ⟨0, [3, 2], [(2, [-2, 0, 1,
  1])]⟩⟩

theorem h87 : Checked 10 true a87 :=
  .run [] (by simp []) (by decide +kernel)

def a88 : State :=
  ⟨1, 3, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3], 4, ⟨0, [3, 2], [(2, [-2, 0, 1, 1])]⟩⟩

theorem h88 : Checked 10 true a88 :=
  .run [a86, a85] (by simp [h86, h85]) (by decide +kernel)

def a89 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 4], 5, ⟨0, [3, 2], []⟩⟩

theorem h89 : Checked 10 true a89 :=
  .run [] (by simp []) (by decide +kernel)

def a90 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 1], 4, ⟨0, [3, 2], []⟩⟩

theorem h90 : Checked 10 true a90 :=
  .run [] (by simp []) (by decide +kernel)

def a91 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3], 4, ⟨0, [3, 2], [(2, [-2, 0, 1, 1])]⟩⟩

theorem h91 : Checked 10 true a91 :=
  .run [a88, a87] (by simp [h88, h87]) (by decide +kernel)

def a92 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h92 : Checked 10 true a92 :=
  .run [a77] (by simp [h77]) (by decide +kernel)

def a93 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h93 : Checked 10 true a93 :=
  .run [a90, a78, a80, a89, a91] (by simp [h90, h78, h80, h89, h91]) (by decide +kernel)

def a94 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 1, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h94 : Checked 10 true a94 :=
  .run [] (by simp []) (by decide +kernel)

def a95 : State :=
  ⟨1, 4, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 2], 3, ⟨0, [3, 2], [(1, [-2, -1, 3])]⟩⟩

theorem h95 : Checked 10 true a95 :=
  .run [] (by simp []) (by decide +kernel)

def a96 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h96 : Checked 10 true a96 :=
  .run [] (by simp []) (by decide +kernel)

def a97 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 2], 3, ⟨0, [3, 2], [(1, [-2, -1, 3])]⟩⟩

theorem h97 : Checked 10 true a97 :=
  .run [a95] (by simp [h95]) (by decide +kernel)

def a98 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 1], 4, ⟨0, [3, 2], [(3, [-3, 0,
  2, 1])]⟩⟩

theorem h98 : Checked 10 true a98 :=
  .run [] (by simp []) (by decide +kernel)

def a99 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-3, -1,
  2, 2])]⟩⟩

theorem h99 : Checked 10 true a99 :=
  .run [] (by simp []) (by decide +kernel)

end TileGcdTen.One
