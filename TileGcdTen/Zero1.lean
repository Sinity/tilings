module

public import TileGcdTen.Search

/-!
# The search without the board, part 1 of 4

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.Zero

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a0 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 2], 3, ⟨0, [3, 2], [(1, [-4, 2, 2])]⟩⟩

theorem h0 : Checked 9 false a0 :=
  .run [] (by simp []) (by decide +kernel)

def a1 : State :=
  ⟨1, 4, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(2, [-4, 2, 1, 1])]⟩⟩

theorem h1 : Checked 9 false a1 :=
  .run [] (by simp []) (by decide +kernel)

def a2 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h2 : Checked 9 false a2 :=
  .run [] (by simp []) (by decide +kernel)

def a3 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3, 2], 4, ⟨0, [3, 2], []⟩⟩

theorem h3 : Checked 9 false a3 :=
  .run [] (by simp []) (by decide +kernel)

def a4 : State :=
  ⟨2, 3, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(2, [-3, 2, 1]), (0,
  [1, -2, 0, 1])]⟩⟩

theorem h4 : Checked 9 false a4 :=
  .run [] (by simp []) (by decide +kernel)

def a5 : State :=
  ⟨1, 5, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 3], 4, ⟨0, [3, 2], [(2, [-3, 2, 1])]⟩⟩

theorem h5 : Checked 9 false a5 :=
  .run [a4] (by simp [h4]) (by decide +kernel)

def a6 : State :=
  ⟨1, 4, [(1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2], 3, ⟨0, [3, 2], [(2, [-3, 2, 1])]⟩⟩

theorem h6 : Checked 9 false a6 :=
  .run [] (by simp []) (by decide +kernel)

def a7 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h7 : Checked 9 false a7 :=
  .run [a0] (by simp [h0]) (by decide +kernel)

def a8 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 1, 2, 1], 3, ⟨0, [3, 2], []⟩⟩

theorem h8 : Checked 9 false a8 :=
  .run [] (by simp []) (by decide +kernel)

def a9 : State :=
  ⟨1, 2, [(0, 3), (0, 2), (0, 1)], [0, 1, 1, 2], 3, ⟨0, [3, 2], [(2, [-3, 2, 1])]⟩⟩

theorem h9 : Checked 9 false a9 :=
  .run [a5, a6] (by simp [h5, h6]) (by decide +kernel)

def a10 : State :=
  ⟨0, 4, [(0, 3), (0, 2), (0, 1)], [0, 1, 1, 1], 2, ⟨0, [3, 2], []⟩⟩

theorem h10 : Checked 9 false a10 :=
  .run [] (by simp []) (by decide +kernel)

def a11 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h11 : Checked 9 false a11 :=
  .run [] (by simp []) (by decide +kernel)

def a12 : State :=
  ⟨1, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3], 4, ⟨0, [3, 2], [(2, [-4, 2, 1, 1])]⟩⟩

theorem h12 : Checked 9 false a12 :=
  .run [] (by simp []) (by decide +kernel)

def a13 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3], 4, ⟨0, [3, 2], [(2, [-4, 2, 1, 1])]⟩⟩

theorem h13 : Checked 9 false a13 :=
  .run [a12] (by simp [h12]) (by decide +kernel)

def a14 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h14 : Checked 9 false a14 :=
  .run [] (by simp []) (by decide +kernel)

def a15 : State :=
  ⟨2, 4, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3], 4, ⟨0, [3, 2], [(2, [-3, 2, 1]), (0,
  [1, -2, 0, 1])]⟩⟩

theorem h15 : Checked 9 false a15 :=
  .run [] (by simp []) (by decide +kernel)

def a16 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3, 3], 4, ⟨0, [3, 2], [(2, [-3, 2,
  1])]⟩⟩

theorem h16 : Checked 9 false a16 :=
  .run [] (by simp []) (by decide +kernel)

def a17 : State :=
  ⟨1, 5, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3], 4, ⟨0, [3, 2], [(2, [-3, 2, 1])]⟩⟩

theorem h17 : Checked 9 false a17 :=
  .run [a16, a15] (by simp [h16, h15]) (by decide +kernel)

def a18 : State :=
  ⟨1, 3, [(1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1], 3, ⟨0, [3, 2], [(2, [-3, 2, 1])]⟩⟩

theorem h18 : Checked 9 false a18 :=
  .run [] (by simp []) (by decide +kernel)

def a19 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 1], 3, ⟨0, [3, 2], []⟩⟩

theorem h19 : Checked 9 false a19 :=
  .run [] (by simp []) (by decide +kernel)

def a20 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h20 : Checked 9 false a20 :=
  .run [a14, a13] (by simp [h14, h13]) (by decide +kernel)

def a21 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 1, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h21 : Checked 9 false a21 :=
  .run [a11] (by simp [h11]) (by decide +kernel)

def a22 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 1, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h22 : Checked 9 false a22 :=
  .run [] (by simp []) (by decide +kernel)

def a23 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 2], 3, ⟨0, [3, 2], [(1, [-4, 1, 3])]⟩⟩

theorem h23 : Checked 9 false a23 :=
  .run [] (by simp []) (by decide +kernel)

def a24 : State :=
  ⟨1, 4, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(1, [-4, 1, 2, 1])]⟩⟩

theorem h24 : Checked 9 false a24 :=
  .run [] (by simp []) (by decide +kernel)

end TileGcdTen.Zero
