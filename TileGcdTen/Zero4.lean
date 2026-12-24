module

public import TileGcdTen.Zero3

/-!
# The search without the board, part 4 of 4

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.Zero

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a75 : State :=
  ⟨2, 4, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, 1, 1]), (3,
  [-5, 0, 3, 1, 1])]⟩⟩

theorem h75 : Checked 9 false a75 :=
  .run [] (by simp []) (by decide +kernel)

def a76 : State :=
  ⟨2, 3, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, 1, 1]), (3,
  [-5, 0, 3, 1, 1])]⟩⟩

theorem h76 : Checked 9 false a76 :=
  .run [a75] (by simp [h75]) (by decide +kernel)

def a77 : State :=
  ⟨3, 4, [(2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, 1, 1]), (3,
  [-3, 0, 2, 1]), (0, [1, 0, -2, 0, 1])]⟩⟩

theorem h77 : Checked 9 false a77 :=
  .run [] (by simp []) (by decide +kernel)

def a78 : State :=
  ⟨2, 5, [(2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, 1, 1]), (3,
  [-3, 0, 2, 1])]⟩⟩

theorem h78 : Checked 9 false a78 :=
  .run [a77] (by simp [h77]) (by decide +kernel)

def a79 : State :=
  ⟨2, 4, [(1, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(1, [-2, 1, 1]), (3, [-3, 0, 2,
  1])]⟩⟩

theorem h79 : Checked 9 false a79 :=
  .run [a78] (by simp [h78]) (by decide +kernel)

def a80 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h80 : Checked 9 false a80 :=
  .run [] (by simp []) (by decide +kernel)

def a81 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h81 : Checked 9 false a81 :=
  .run [a73, a72] (by simp [h73, h72]) (by decide +kernel)

def a82 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h82 : Checked 9 false a82 :=
  .run [a74] (by simp [h74]) (by decide +kernel)

def a83 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h83 : Checked 9 false a83 :=
  .run [a76] (by simp [h76]) (by decide +kernel)

def a84 : State :=
  ⟨1, 4, [(1, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h84 : Checked 9 false a84 :=
  .run [a81, a80, a82, a83, a79] (by simp [h81, h80, h82, h83, h79]) (by decide +kernel)

def a85 : State :=
  ⟨1, 4, [(1, 3), (0, 2), (0, 1)], [0, 1, 2, 0], 3, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h85 : Checked 9 false a85 :=
  .run [a70] (by simp [h70]) (by decide +kernel)

def a86 : State :=
  ⟨2, 3, [(1, 3), (1, 2), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(1, [-2, 1, 1]), (3, [-5,
  0, 4, 1])]⟩⟩

theorem h86 : Checked 9 false a86 :=
  .run [] (by simp []) (by decide +kernel)

def a87 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (1, 2), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, 1,
  1])]⟩⟩

theorem h87 : Checked 9 false a87 :=
  .run [] (by simp []) (by decide +kernel)

def a88 : State :=
  ⟨1, 4, [(1, 3), (1, 2), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h88 : Checked 9 false a88 :=
  .run [a87, a86] (by simp [h87, h86]) (by decide +kernel)

def a89 : State :=
  ⟨1, 3, [(1, 2), (0, 2), (0, 1)], [0, 1, 2], 3, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h89 : Checked 9 false a89 :=
  .run [a88] (by simp [h88]) (by decide +kernel)

def a90 : State :=
  ⟨0, 4, [(0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h90 : Checked 9 false a90 :=
  .run [a67, a66, a44, a43, a45, a65, a68] (by simp [h67, h66, h44, h43, h45, h65, h68])
  (by decide +kernel)

def a91 : State :=
  ⟨0, 4, [(0, 3), (0, 2), (0, 1)], [0, 1, 2, 1], 3, ⟨0, [3, 2], []⟩⟩

theorem h91 : Checked 9 false a91 :=
  .run [a19, a21, a20, a17, a18] (by simp [h19, h21, h20, h17, h18]) (by decide +kernel)

def a92 : State :=
  ⟨0, 3, [(0, 2), (0, 1)], [0, 1, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h92 : Checked 9 false a92 :=
  .run [a91, a33, a23, a31, a32, a90, a85, a71, a84, a89] (by simp [h91, h33, h23, h31, h32, h90,
  h85, h71, h84, h89]) (by decide +kernel)

theorem all : Checked 9 false start :=
  .run [a10, a8, a7, a3, a2, a1, a9, a92] (by simp [h10, h8, h7, h3, h2, h1, h9, h92])
  (by decide +kernel)

end TileGcdTen.Zero
