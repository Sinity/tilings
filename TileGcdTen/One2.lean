module

public import TileGcdTen.One1

/-!
# The search that contains the board, part 2 of 10

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.One

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a25 : State :=
  ⟨3, 4, [(2, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 3], 4, ⟨0, [3, 2], [(0, [1, -3,
  1, 1])]⟩⟩

theorem h25 : Checked 10 true a25 :=
  .run [a24] (by simp [h24]) (by decide +kernel)

def a26 : State :=
  ⟨2, 7, [(2, 6), (2, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 3, 3], 4, ⟨0, [3, 2],
  []⟩⟩

theorem h26 : Checked 10 true a26 :=
  .run [] (by simp []) (by decide +kernel)

def a27 : State :=
  ⟨2, 7, [(2, 6), (2, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 3, 4], 5, ⟨0, [3, 2],
  []⟩⟩

theorem h27 : Checked 10 true a27 :=
  .run [] (by simp []) (by decide +kernel)

def a28 : State :=
  ⟨4, 5, [(3, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 3], 4, ⟨0, [3, 2], [(0, [1, -2,
  1]), (3, [0, -3, 2, 1])]⟩⟩

theorem h28 : Checked 10 true a28 :=
  .run [] (by simp []) (by decide +kernel)

def a29 : State :=
  ⟨3, 7, [(3, 6), (3, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 3, 4], 5, ⟨0, [3, 2],
  [(0, [1, -2, 1])]⟩⟩

theorem h29 : Checked 10 true a29 :=
  .run [] (by simp []) (by decide +kernel)

def a30 : State :=
  ⟨3, 6, [(3, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 3], 4, ⟨0, [3, 2], [(0, [1, -2,
  1])]⟩⟩

theorem h30 : Checked 10 true a30 :=
  .run [a29, a28] (by simp [h29, h28]) (by decide +kernel)

def a31 : State :=
  ⟨3, 5, [(2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2], 3, ⟨0, [3, 2], [(0, [1, -2, 1])]⟩⟩

theorem h31 : Checked 10 true a31 :=
  .run [a30] (by simp [h30]) (by decide +kernel)

def a32 : State :=
  ⟨2, 6, [(2, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 0], 3, ⟨0, [3, 2], []⟩⟩

theorem h32 : Checked 10 true a32 :=
  .run [] (by simp []) (by decide +kernel)

def a33 : State :=
  ⟨2, 6, [(2, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h33 : Checked 10 true a33 :=
  .run [a23] (by simp [h23]) (by decide +kernel)

def a34 : State :=
  ⟨2, 6, [(2, 5), (2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h34 : Checked 10 true a34 :=
  .run [a26, a27, a25] (by simp [h26, h27, h25]) (by decide +kernel)

def a35 : State :=
  ⟨2, 5, [(2, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 0], 2, ⟨0, [3, 2], []⟩⟩

theorem h35 : Checked 10 true a35 :=
  .run [a22] (by simp [h22]) (by decide +kernel)

def a36 : State :=
  ⟨3, 4, [(2, 4), (2, 3), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2], 3, ⟨0, [3, 2], [(2, [2, -3,
  1])]⟩⟩

theorem h36 : Checked 10 true a36 :=
  .run [] (by simp []) (by decide +kernel)

def a37 : State :=
  ⟨2, 5, [(2, 4), (2, 3), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h37 : Checked 10 true a37 :=
  .run [a36] (by simp [h36]) (by decide +kernel)

def a38 : State :=
  ⟨2, 3, [(1, 3), (0, 2), (0, 1)], [0, 1, 1, 0], 2, ⟨0, [3, 2], []⟩⟩

theorem h38 : Checked 10 true a38 :=
  .run [a35, a32, a33, a34, a31, a37] (by simp [h35, h32, h33, h34, h31, h37]) (by decide +kernel)

def a39 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 0, 0], 2, ⟨0, [3, 2], []⟩⟩

theorem h39 : Checked 10 true a39 :=
  .run [] (by simp []) (by decide +kernel)

def a40 : State :=
  ⟨2, 3, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 0, 3], 4, ⟨0, [3, 2], [(2, [0, -2,
  1, 1])]⟩⟩

theorem h40 : Checked 10 true a40 :=
  .run [] (by simp []) (by decide +kernel)

def a41 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 0, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h41 : Checked 10 true a41 :=
  .run [a40] (by simp [h40]) (by decide +kernel)

def a42 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 0, 0], 3, ⟨0, [3, 2], []⟩⟩

theorem h42 : Checked 10 true a42 :=
  .run [] (by simp []) (by decide +kernel)

def a43 : State :=
  ⟨2, 4, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -2,
  2, 1])]⟩⟩

theorem h43 : Checked 10 true a43 :=
  .run [] (by simp []) (by decide +kernel)

def a44 : State :=
  ⟨2, 6, [(2, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1,
  2])]⟩⟩

theorem h44 : Checked 10 true a44 :=
  .run [] (by simp []) (by decide +kernel)

def a45 : State :=
  ⟨2, 4, [(1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 2], 3, ⟨0, [3, 2], [(0, [-1, -1, 2])]⟩⟩

theorem h45 : Checked 10 true a45 :=
  .run [a44] (by simp [h44]) (by decide +kernel)

def a46 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h46 : Checked 10 true a46 :=
  .run [a43] (by simp [h43]) (by decide +kernel)

def a47 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 2, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h47 : Checked 10 true a47 :=
  .run [] (by simp []) (by decide +kernel)

def a48 : State :=
  ⟨2, 3, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(2, [0, -2,
  1, 1])]⟩⟩

theorem h48 : Checked 10 true a48 :=
  .run [] (by simp []) (by decide +kernel)

def a49 : State :=
  ⟨2, 4, [(1, 5), (1, 4), (1, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(0, [-1, -2,
  2, 1])]⟩⟩

theorem h49 : Checked 10 true a49 :=
  .run [] (by simp []) (by decide +kernel)

end TileGcdTen.One
