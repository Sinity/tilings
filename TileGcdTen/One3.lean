module

public import TileGcdTen.One2

/-!
# The search that contains the board, part 3 of 10

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.One

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a50 : State :=
  ⟨2, 5, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(0, [-1, -2,
  1, 2])]⟩⟩

theorem h50 : Checked 10 true a50 :=
  .run [] (by simp []) (by decide +kernel)

def a51 : State :=
  ⟨2, 3, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(0, [-1, -2,
  1, 2])]⟩⟩

theorem h51 : Checked 10 true a51 :=
  .run [a50] (by simp [h50]) (by decide +kernel)

def a52 : State :=
  ⟨2, 5, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(0, [-1, -2,
  1, 1, 1])]⟩⟩

theorem h52 : Checked 10 true a52 :=
  .run [] (by simp []) (by decide +kernel)

def a53 : State :=
  ⟨2, 4, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(0, [-1, -2,
  1, 1, 1])]⟩⟩

theorem h53 : Checked 10 true a53 :=
  .run [a52] (by simp [h52]) (by decide +kernel)

def a54 : State :=
  ⟨3, 4, [(2, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1]), (2, [0, 3, -1, -2])]⟩⟩

theorem h54 : Checked 10 true a54 :=
  .run [] (by simp []) (by decide +kernel)

def a55 : State :=
  ⟨3, 5, [(2, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1]), (2, [0, 3, -1, -1, -1])]⟩⟩

theorem h55 : Checked 10 true a55 :=
  .run [] (by simp []) (by decide +kernel)

def a56 : State :=
  ⟨2, 6, [(2, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h56 : Checked 10 true a56 :=
  .run [a55] (by simp [h55]) (by decide +kernel)

def a57 : State :=
  ⟨2, 6, [(2, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h57 : Checked 10 true a57 :=
  .run [] (by simp []) (by decide +kernel)

def a58 : State :=
  ⟨2, 6, [(2, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h58 : Checked 10 true a58 :=
  .run [] (by simp []) (by decide +kernel)

def a59 : State :=
  ⟨3, 5, [(2, 4), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1]), (2, [0, 3, -1, -2])]⟩⟩

theorem h59 : Checked 10 true a59 :=
  .run [] (by simp []) (by decide +kernel)

def a60 : State :=
  ⟨3, 4, [(2, 4), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1]), (2, [0, 3, -1, -2])]⟩⟩

theorem h60 : Checked 10 true a60 :=
  .run [a59] (by simp [h59]) (by decide +kernel)

def a61 : State :=
  ⟨2, 6, [(2, 5), (2, 4), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1])]⟩⟩

theorem h61 : Checked 10 true a61 :=
  .run [] (by simp []) (by decide +kernel)

def a62 : State :=
  ⟨2, 5, [(2, 4), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h62 : Checked 10 true a62 :=
  .run [a61, a60] (by simp [h61, h60]) (by decide +kernel)

def a63 : State :=
  ⟨3, 5, [(2, 3), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1]), (3, [0, 3, -2, -1])]⟩⟩

theorem h63 : Checked 10 true a63 :=
  .run [] (by simp []) (by decide +kernel)

def a64 : State :=
  ⟨3, 4, [(2, 3), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1]), (3, [0, 3, -2, -1])]⟩⟩

theorem h64 : Checked 10 true a64 :=
  .run [a63] (by simp [h63]) (by decide +kernel)

def a65 : State :=
  ⟨2, 5, [(2, 3), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h65 : Checked 10 true a65 :=
  .run [a64] (by simp [h64]) (by decide +kernel)

def a66 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 4], 5, ⟨0, [3, 2], []⟩⟩

theorem h66 : Checked 10 true a66 :=
  .run [a53] (by simp [h53]) (by decide +kernel)

def a67 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h67 : Checked 10 true a67 :=
  .run [a51] (by simp [h51]) (by decide +kernel)

def a68 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 2], 4, ⟨0, [3, 2], []⟩⟩

theorem h68 : Checked 10 true a68 :=
  .run [a49] (by simp [h49]) (by decide +kernel)

def a69 : State :=
  ⟨2, 3, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1, 1])]⟩⟩

theorem h69 : Checked 10 true a69 :=
  .run [a58, a57, a54, a56, a62, a65] (by simp [h58, h57, h54, h56, h62, h65]) (by decide +kernel)

def a70 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h70 : Checked 10 true a70 :=
  .run [a48, a68, a67, a66, a69] (by simp [h48, h68, h67, h66, h69]) (by decide +kernel)

def a71 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h71 : Checked 10 true a71 :=
  .run [a47, a46, a45] (by simp [h47, h46, h45]) (by decide +kernel)

def a72 : State :=
  ⟨1, 2, [(0, 2), (0, 1)], [0, 1, 1], 2, ⟨0, [3, 2], []⟩⟩

theorem h72 : Checked 10 true a72 :=
  .run [a39, a21, a20, a38, a42, a41, a71, a70] (by simp [h39, h21, h20, h38, h42, h41, h71, h70])
  (by decide +kernel)

def a73 : State :=
  ⟨0, 4, [(0, 3), (0, 2), (0, 1)], [0, 1, 1, 1], 2, ⟨0, [3, 2], []⟩⟩

theorem h73 : Checked 10 true a73 :=
  .run [a1, a0] (by simp [h1, h0]) (by decide +kernel)

def a74 : State :=
  ⟨1, 3, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 1], 3, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h74 : Checked 10 true a74 :=
  .run [] (by simp []) (by decide +kernel)

end TileGcdTen.One
