module

public import TileGcdTen.One6

/-!
# The search that contains the board, part 7 of 10

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.One

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a150 : State :=
  ⟨1, 3, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 3], 4, ⟨0, [3, 2], [(1, [-3, -1,
  1, 3])]⟩⟩

theorem h150 : Checked 10 true a150 :=
  .run [] (by simp []) (by decide +kernel)

def a151 : State :=
  ⟨1, 4, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 4], 5, ⟨0, [3, 2], [(1, [-3, -1,
  1, 2, 1])]⟩⟩

theorem h151 : Checked 10 true a151 :=
  .run [] (by simp []) (by decide +kernel)

def a152 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 4], 5, ⟨0, [3, 2], [(1, [-3, -1,
  1, 2, 1])]⟩⟩

theorem h152 : Checked 10 true a152 :=
  .run [a151] (by simp [h151]) (by decide +kernel)

def a153 : State :=
  ⟨2, 3, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 0], 4, ⟨0, [3, 2], [(1, [-2, -1,
  1, 2])]⟩⟩

theorem h153 : Checked 10 true a153 :=
  .run [] (by simp []) (by decide +kernel)

def a154 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, -1,
  1, 2])]⟩⟩

theorem h154 : Checked 10 true a154 :=
  .run [] (by simp []) (by decide +kernel)

def a155 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 4], 5, ⟨0, [3, 2], [(1,
  [-2, -1, 1, 2])]⟩⟩

theorem h155 : Checked 10 true a155 :=
  .run [] (by simp []) (by decide +kernel)

def a156 : State :=
  ⟨1, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-2, -1, 1, 2])]⟩⟩

theorem h156 : Checked 10 true a156 :=
  .run [a153, a154] (by simp [h153, h154]) (by decide +kernel)

def a157 : State :=
  ⟨1, 5, [(1, 3), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-2, -1, 1,
  2])]⟩⟩

theorem h157 : Checked 10 true a157 :=
  .run [] (by simp []) (by decide +kernel)

def a158 : State :=
  ⟨1, 6, [(1, 5), (1, 2), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 4], 5, ⟨0, [3, 2], [(1,
  [-2, -1, 1, 2])]⟩⟩

theorem h158 : Checked 10 true a158 :=
  .run [] (by simp []) (by decide +kernel)

def a159 : State :=
  ⟨1, 4, [(1, 2), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-2, -1, 1,
  2])]⟩⟩

theorem h159 : Checked 10 true a159 :=
  .run [a158] (by simp [h158]) (by decide +kernel)

def a160 : State :=
  ⟨1, 3, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(1, [-2, -1, 1, 2])]⟩⟩

theorem h160 : Checked 10 true a160 :=
  .run [a156, a155, a157] (by simp [h156, h155, h157]) (by decide +kernel)

def a161 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h161 : Checked 10 true a161 :=
  .run [a150] (by simp [h150]) (by decide +kernel)

def a162 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 2], 4, ⟨0, [3, 2], []⟩⟩

theorem h162 : Checked 10 true a162 :=
  .run [a149] (by simp [h149]) (by decide +kernel)

def a163 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 1], 4, ⟨0, [3, 2], []⟩⟩

theorem h163 : Checked 10 true a163 :=
  .run [a148] (by simp [h148]) (by decide +kernel)

def a164 : State :=
  ⟨1, 3, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 2], 5, ⟨0, [3, 2], [(1, [-3, -1,
  2, 1, 1])]⟩⟩

theorem h164 : Checked 10 true a164 :=
  .run [] (by simp []) (by decide +kernel)

def a165 : State :=
  ⟨1, 4, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 3], 5, ⟨0, [3, 2], [(1, [-3, -1,
  1, 2, 1])]⟩⟩

theorem h165 : Checked 10 true a165 :=
  .run [] (by simp []) (by decide +kernel)

def a166 : State :=
  ⟨1, 2, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 3], 5, ⟨0, [3, 2], [(1, [-3, -1,
  1, 2, 1])]⟩⟩

theorem h166 : Checked 10 true a166 :=
  .run [a165] (by simp [h165]) (by decide +kernel)

def a167 : State :=
  ⟨1, 4, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(1, [-3, -1,
  1, 1, 2])]⟩⟩

theorem h167 : Checked 10 true a167 :=
  .run [] (by simp []) (by decide +kernel)

def a168 : State :=
  ⟨1, 3, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(1, [-3, -1,
  1, 1, 2])]⟩⟩

theorem h168 : Checked 10 true a168 :=
  .run [a167] (by simp [h167]) (by decide +kernel)

def a169 : State :=
  ⟨2, 5, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 0], 5, ⟨0, [3, 2], [(1, [-2, -1,
  1, 1, 1])]⟩⟩

theorem h169 : Checked 10 true a169 :=
  .run [] (by simp []) (by decide +kernel)

def a170 : State :=
  ⟨2, 4, [(2, 3), (1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 0], 5, ⟨0, [3, 2], [(1,
  [-2, -1, 1, 1, 1])]⟩⟩

theorem h170 : Checked 10 true a170 :=
  .run [] (by simp []) (by decide +kernel)

def a171 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 5], 6, ⟨0, [3, 2], [(1, [-2, -1,
  1, 1, 1])]⟩⟩

theorem h171 : Checked 10 true a171 :=
  .run [] (by simp []) (by decide +kernel)

def a172 : State :=
  ⟨1, 6, [(1, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 0], 5, ⟨0, [3, 2], [(1, [-2, -1,
  1, 1, 1])]⟩⟩

theorem h172 : Checked 10 true a172 :=
  .run [a169, a170] (by simp [h169, h170]) (by decide +kernel)

def a173 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(1,
  [-2, -1, 1, 1, 1])]⟩⟩

theorem h173 : Checked 10 true a173 :=
  .run [] (by simp []) (by decide +kernel)

def a174 : State :=
  ⟨1, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, -1, 1, 1,
  1])]⟩⟩

theorem h174 : Checked 10 true a174 :=
  .run [a172, a171] (by simp [h172, h171]) (by decide +kernel)

end TileGcdTen.One
