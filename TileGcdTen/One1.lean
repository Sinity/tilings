module

public import TileGcdTen.Zero4

/-!
# The search that contains the board, part 1 of 10

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.One

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a0 : State :=
  ⟨1, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 1, 2], 3, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h0 : Checked 10 true a0 :=
  .run [] (by simp []) (by decide +kernel)

def a1 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 1, 2, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h1 : Checked 10 true a1 :=
  .run [] (by simp []) (by decide +kernel)

def a2 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 1], 3, ⟨0, [3, 2], [(1, [-2, 1, 1])]⟩⟩

theorem h2 : Checked 10 true a2 :=
  .run [] (by simp []) (by decide +kernel)

def a3 : State :=
  ⟨1, 4, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(3, [-3, 0,
  2, 1])]⟩⟩

theorem h3 : Checked 10 true a3 :=
  .run [] (by simp []) (by decide +kernel)

def a4 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h4 : Checked 10 true a4 :=
  .run [a3] (by simp [h3]) (by decide +kernel)

def a5 : State :=
  ⟨1, 4, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(3, [-3, 0,
  2, 1])]⟩⟩

theorem h5 : Checked 10 true a5 :=
  .run [] (by simp []) (by decide +kernel)

def a6 : State :=
  ⟨1, 4, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(2, [-3, 0,
  1, 2])]⟩⟩

theorem h6 : Checked 10 true a6 :=
  .run [] (by simp []) (by decide +kernel)

def a7 : State :=
  ⟨2, 5, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(2, [-2, 0,
  1, 1])]⟩⟩

theorem h7 : Checked 10 true a7 :=
  .run [] (by simp []) (by decide +kernel)

def a8 : State :=
  ⟨2, 4, [(2, 3), (1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(2,
  [-2, 0, 1, 1])]⟩⟩

theorem h8 : Checked 10 true a8 :=
  .run [] (by simp []) (by decide +kernel)

def a9 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(2, [-2, 0,
  1, 1])]⟩⟩

theorem h9 : Checked 10 true a9 :=
  .run [] (by simp []) (by decide +kernel)

def a10 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(2, [-2, 0,
  1, 1])]⟩⟩

theorem h10 : Checked 10 true a10 :=
  .run [a7, a8] (by simp [h7, h8]) (by decide +kernel)

def a11 : State :=
  ⟨1, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(2, [-2, 0, 1, 1])]⟩⟩

theorem h11 : Checked 10 true a11 :=
  .run [a10, a9] (by simp [h10, h9]) (by decide +kernel)

def a12 : State :=
  ⟨1, 5, [(1, 3), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(2, [-2, 0, 1,
  1])]⟩⟩

theorem h12 : Checked 10 true a12 :=
  .run [] (by simp []) (by decide +kernel)

def a13 : State :=
  ⟨1, 4, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(2, [-2, 0, 1, 1])]⟩⟩

theorem h13 : Checked 10 true a13 :=
  .run [a11] (by simp [h11]) (by decide +kernel)

def a14 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h14 : Checked 10 true a14 :=
  .run [a6] (by simp [h6]) (by decide +kernel)

def a15 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 2], 4, ⟨0, [3, 2], []⟩⟩

theorem h15 : Checked 10 true a15 :=
  .run [a5] (by simp [h5]) (by decide +kernel)

def a16 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 4], 5, ⟨0, [3, 2], []⟩⟩

theorem h16 : Checked 10 true a16 :=
  .run [] (by simp []) (by decide +kernel)

def a17 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 1], 3, ⟨0, [3, 2], []⟩⟩

theorem h17 : Checked 10 true a17 :=
  .run [a2] (by simp [h2]) (by decide +kernel)

def a18 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h18 : Checked 10 true a18 :=
  .run [a15, a14, a16, a13, a12] (by simp [h15, h14, h16, h13, h12]) (by decide +kernel)

def a19 : State :=
  ⟨2, 3, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 3], 4, ⟨0, [3, 2], [(2, [0, -2,
  1, 1])]⟩⟩

theorem h19 : Checked 10 true a19 :=
  .run [] (by simp []) (by decide +kernel)

def a20 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h20 : Checked 10 true a20 :=
  .run [a19] (by simp [h19]) (by decide +kernel)

def a21 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 0], 3, ⟨0, [3, 2], []⟩⟩

theorem h21 : Checked 10 true a21 :=
  .run [] (by simp []) (by decide +kernel)

def a22 : State :=
  ⟨3, 4, [(2, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 0, 2], 3, ⟨0, [3, 2], [(2, [2, -3,
  1])]⟩⟩

theorem h22 : Checked 10 true a22 :=
  .run [] (by simp []) (by decide +kernel)

def a23 : State :=
  ⟨3, 4, [(2, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 2], 3, ⟨0, [3, 2], [(0, [1, -3,
  2])]⟩⟩

theorem h23 : Checked 10 true a23 :=
  .run [] (by simp []) (by decide +kernel)

def a24 : State :=
  ⟨3, 6, [(2, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 3], 4, ⟨0, [3, 2], [(0, [1, -3,
  1, 1])]⟩⟩

theorem h24 : Checked 10 true a24 :=
  .run [] (by simp []) (by decide +kernel)

end TileGcdTen.One
