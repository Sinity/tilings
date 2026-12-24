module

public import TileGcdTen.Zero2

/-!
# The search without the board, part 3 of 4

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.Zero

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a50 : State :=
  ⟨2, 3, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(1, [-3, 1, 1, 1]), (3,
  [-5, 0, 3, 2])]⟩⟩

theorem h50 : Checked 9 false a50 :=
  .run [] (by simp []) (by decide +kernel)

def a51 : State :=
  ⟨2, 3, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-3, 1, 1, 1]), (2,
  [-5, 0, 2, 3])]⟩⟩

theorem h51 : Checked 9 false a51 :=
  .run [] (by simp []) (by decide +kernel)

def a52 : State :=
  ⟨2, 3, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-3, 1, 1, 1]), (4,
  [-5, 0, 2, 2, 1])]⟩⟩

theorem h52 : Checked 9 false a52 :=
  .run [] (by simp []) (by decide +kernel)

def a53 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(1, [-3, 1,
  1, 1])]⟩⟩

theorem h53 : Checked 9 false a53 :=
  .run [] (by simp []) (by decide +kernel)

def a54 : State :=
  ⟨1, 5, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-3, 1, 1, 1])]⟩⟩

theorem h54 : Checked 9 false a54 :=
  .run [a51] (by simp [h51]) (by decide +kernel)

def a55 : State :=
  ⟨1, 5, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-3, 1, 1, 1])]⟩⟩

theorem h55 : Checked 9 false a55 :=
  .run [a53, a52] (by simp [h53, h52]) (by decide +kernel)

def a56 : State :=
  ⟨1, 5, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(1, [-3, 1, 1, 1])]⟩⟩

theorem h56 : Checked 9 false a56 :=
  .run [] (by simp []) (by decide +kernel)

def a57 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-3, 1, 1,
  1])]⟩⟩

theorem h57 : Checked 9 false a57 :=
  .run [] (by simp []) (by decide +kernel)

def a58 : State :=
  ⟨2, 3, [(1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(1, [-3, 1, 1, 1]), (2,
  [-5, 0, 2, 3])]⟩⟩

theorem h58 : Checked 9 false a58 :=
  .run [] (by simp []) (by decide +kernel)

def a59 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-3, 1, 1,
  1])]⟩⟩

theorem h59 : Checked 9 false a59 :=
  .run [] (by simp []) (by decide +kernel)

def a60 : State :=
  ⟨1, 4, [(0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(1, [-3, 1, 1, 1])]⟩⟩

theorem h60 : Checked 9 false a60 :=
  .run [a56, a50, a54, a55] (by simp [h56, h50, h54, h55]) (by decide +kernel)

def a61 : State :=
  ⟨1, 5, [(1, 4), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-3, 1, 1,
  1])]⟩⟩

theorem h61 : Checked 9 false a61 :=
  .run [] (by simp []) (by decide +kernel)

def a62 : State :=
  ⟨2, 3, [(1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(1, [-3, 1, 1, 1]), (3,
  [-5, 0, 3, 2])]⟩⟩

theorem h62 : Checked 9 false a62 :=
  .run [] (by simp []) (by decide +kernel)

def a63 : State :=
  ⟨1, 4, [(1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(1, [-3, 1, 1, 1])]⟩⟩

theorem h63 : Checked 9 false a63 :=
  .run [a61, a62] (by simp [h61, h62]) (by decide +kernel)

def a64 : State :=
  ⟨1, 3, [(0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(1, [-3, 1, 1, 1])]⟩⟩

theorem h64 : Checked 9 false a64 :=
  .run [a60, a59, a57, a58] (by simp [h60, h59, h57, h58]) (by decide +kernel)

def a65 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], []⟩⟩

theorem h65 : Checked 9 false a65 :=
  .run [a49] (by simp [h49]) (by decide +kernel)

def a66 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], []⟩⟩

theorem h66 : Checked 9 false a66 :=
  .run [a39, a38] (by simp [h39, h38]) (by decide +kernel)

def a67 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1], 4, ⟨0, [3, 2], []⟩⟩

theorem h67 : Checked 9 false a67 :=
  .run [a36, a35] (by simp [h36, h35]) (by decide +kernel)

def a68 : State :=
  ⟨1, 2, [(0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(1, [-3, 1, 1, 1])]⟩⟩

theorem h68 : Checked 9 false a68 :=
  .run [a64, a63] (by simp [h64, h63]) (by decide +kernel)

def a69 : State :=
  ⟨2, 3, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 0, 3], 4, ⟨0, [3, 2], [(1, [-2, 1, 1]), (3,
  [-4, 0, 3, 1])]⟩⟩

theorem h69 : Checked 9 false a69 :=
  .run [] (by simp []) (by decide +kernel)

def a70 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 0, 3], 4, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h70 : Checked 9 false a70 :=
  .run [a69] (by simp [h69]) (by decide +kernel)

def a71 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h71 : Checked 9 false a71 :=
  .run [] (by simp []) (by decide +kernel)

def a72 : State :=
  ⟨2, 4, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(1, [-2, 1, 1]), (3,
  [-4, 0, 3, 1])]⟩⟩

theorem h72 : Checked 9 false a72 :=
  .run [] (by simp []) (by decide +kernel)

def a73 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 3], 4, ⟨0, [3, 2], [(1, [-2, 1,
  1])]⟩⟩

theorem h73 : Checked 9 false a73 :=
  .run [] (by simp []) (by decide +kernel)

def a74 : State :=
  ⟨2, 3, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-2, 1, 1]), (3,
  [-5, 0, 3, 2])]⟩⟩

theorem h74 : Checked 9 false a74 :=
  .run [] (by simp []) (by decide +kernel)

end TileGcdTen.Zero
