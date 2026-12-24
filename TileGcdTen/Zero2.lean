module

public import TileGcdTen.Zero1

/-!
# The search without the board, part 2 of 4

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.Zero

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a25 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(1, [-4, 1, 2, 1])]⟩⟩

theorem h25 : Checked 9 false a25 :=
  .run [a24] (by simp [h24]) (by decide +kernel)

def a26 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h26 : Checked 9 false a26 :=
  .run [] (by simp []) (by decide +kernel)

def a27 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-3, 1,
  2])]⟩⟩

theorem h27 : Checked 9 false a27 :=
  .run [] (by simp []) (by decide +kernel)

def a28 : State :=
  ⟨1, 5, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], [(1, [-3, 1, 2])]⟩⟩

theorem h28 : Checked 9 false a28 :=
  .run [a27] (by simp [h27]) (by decide +kernel)

def a29 : State :=
  ⟨1, 4, [(1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2], 3, ⟨0, [3, 2], [(1, [-3, 1, 2])]⟩⟩

theorem h29 : Checked 9 false a29 :=
  .run [] (by simp []) (by decide +kernel)

def a30 : State :=
  ⟨1, 3, [(1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2], 3, ⟨0, [3, 2], [(1, [-3, 1, 2])]⟩⟩

theorem h30 : Checked 9 false a30 :=
  .run [] (by simp []) (by decide +kernel)

def a31 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h31 : Checked 9 false a31 :=
  .run [a26, a25] (by simp [h26, h25]) (by decide +kernel)

def a32 : State :=
  ⟨1, 2, [(0, 3), (0, 2), (0, 1)], [0, 1, 2, 2], 3, ⟨0, [3, 2], [(1, [-3, 1, 2])]⟩⟩

theorem h32 : Checked 9 false a32 :=
  .run [a28, a29, a30] (by simp [h28, h29, h30]) (by decide +kernel)

def a33 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 2, 1], 3, ⟨0, [3, 2], []⟩⟩

theorem h33 : Checked 9 false a33 :=
  .run [a22] (by simp [h22]) (by decide +kernel)

def a34 : State :=
  ⟨1, 4, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1], 4, ⟨0, [3, 2], [(2, [-4, 2, 1, 1])]⟩⟩

theorem h34 : Checked 9 false a34 :=
  .run [] (by simp []) (by decide +kernel)

def a35 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1], 4, ⟨0, [3, 2], [(2, [-4, 2, 1, 1])]⟩⟩

theorem h35 : Checked 9 false a35 :=
  .run [a34] (by simp [h34]) (by decide +kernel)

def a36 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h36 : Checked 9 false a36 :=
  .run [] (by simp []) (by decide +kernel)

def a37 : State :=
  ⟨1, 4, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(1, [-4, 1, 2, 1])]⟩⟩

theorem h37 : Checked 9 false a37 :=
  .run [] (by simp []) (by decide +kernel)

def a38 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(1, [-4, 1, 2, 1])]⟩⟩

theorem h38 : Checked 9 false a38 :=
  .run [a37] (by simp [h37]) (by decide +kernel)

def a39 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h39 : Checked 9 false a39 :=
  .run [] (by simp []) (by decide +kernel)

def a40 : State :=
  ⟨1, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-4, 1, 1, 2])]⟩⟩

theorem h40 : Checked 9 false a40 :=
  .run [] (by simp []) (by decide +kernel)

def a41 : State :=
  ⟨1, 4, [(1, 3), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-4, 1, 1,
  2])]⟩⟩

theorem h41 : Checked 9 false a41 :=
  .run [] (by simp []) (by decide +kernel)

def a42 : State :=
  ⟨1, 3, [(1, 2), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-4, 1, 1,
  2])]⟩⟩

theorem h42 : Checked 9 false a42 :=
  .run [] (by simp []) (by decide +kernel)

def a43 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 2], 4, ⟨0, [3, 2], []⟩⟩

theorem h43 : Checked 9 false a43 :=
  .run [] (by simp []) (by decide +kernel)

def a44 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 1], 4, ⟨0, [3, 2], []⟩⟩

theorem h44 : Checked 9 false a44 :=
  .run [] (by simp []) (by decide +kernel)

def a45 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-4, 1, 1, 2])]⟩⟩

theorem h45 : Checked 9 false a45 :=
  .run [a40, a41, a42] (by simp [h40, h41, h42]) (by decide +kernel)

def a46 : State :=
  ⟨1, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-4, 1, 1, 1,
  1])]⟩⟩

theorem h46 : Checked 9 false a46 :=
  .run [] (by simp []) (by decide +kernel)

def a47 : State :=
  ⟨1, 4, [(1, 3), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-4, 1, 1,
  1, 1])]⟩⟩

theorem h47 : Checked 9 false a47 :=
  .run [] (by simp []) (by decide +kernel)

def a48 : State :=
  ⟨1, 4, [(1, 2), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-4, 1, 1,
  1, 1])]⟩⟩

theorem h48 : Checked 9 false a48 :=
  .run [] (by simp []) (by decide +kernel)

def a49 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-4, 1, 1, 1,
  1])]⟩⟩

theorem h49 : Checked 9 false a49 :=
  .run [a46, a47, a48] (by simp [h46, h47, h48]) (by decide +kernel)

end TileGcdTen.Zero
