module

public import TileGcdTen.One8

/-!
# The search that contains the board, part 9 of 10

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.One

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a200 : State :=
  ⟨2, 4, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h200 : Checked 10 true a200 :=
  .run [a199] (by simp [h199]) (by decide +kernel)

def a201 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h201 : Checked 10 true a201 :=
  .run [a200] (by simp [h200]) (by decide +kernel)

def a202 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h202 : Checked 10 true a202 :=
  .run [] (by simp []) (by decide +kernel)

def a203 : State :=
  ⟨2, 5, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 2], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h203 : Checked 10 true a203 :=
  .run [] (by simp []) (by decide +kernel)

def a204 : State :=
  ⟨2, 4, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 2], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h204 : Checked 10 true a204 :=
  .run [a203] (by simp [h203]) (by decide +kernel)

def a205 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h205 : Checked 10 true a205 :=
  .run [] (by simp []) (by decide +kernel)

def a206 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3, 2], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h206 : Checked 10 true a206 :=
  .run [a204] (by simp [h204]) (by decide +kernel)

def a207 : State :=
  ⟨2, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1]), (2, [0, 0, 1, 1, -2])]⟩⟩

theorem h207 : Checked 10 true a207 :=
  .run [] (by simp []) (by decide +kernel)

def a208 : State :=
  ⟨2, 5, [(2, 4), (1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1]), (2, [0, 0, 1, 1, -2])]⟩⟩

theorem h208 : Checked 10 true a208 :=
  .run [] (by simp []) (by decide +kernel)

def a209 : State :=
  ⟨2, 4, [(2, 3), (1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1]), (2, [0, 0, 1, 1, -2])]⟩⟩

theorem h209 : Checked 10 true a209 :=
  .run [] (by simp []) (by decide +kernel)

def a210 : State :=
  ⟨2, 3, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1]), (2, [0, 0, 1, 1, -2])]⟩⟩

theorem h210 : Checked 10 true a210 :=
  .run [a207, a208, a209] (by simp [h207, h208, h209]) (by decide +kernel)

def a211 : State :=
  ⟨2, 5, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 5], 6, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1]), (2, [0, 0, 1, 1, -1, -1])]⟩⟩

theorem h211 : Checked 10 true a211 :=
  .run [] (by simp []) (by decide +kernel)

def a212 : State :=
  ⟨2, 4, [(2, 3), (1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 5], 6, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1]), (2, [0, 0, 1, 1, -1, -1])]⟩⟩

theorem h212 : Checked 10 true a212 :=
  .run [] (by simp []) (by decide +kernel)

def a213 : State :=
  ⟨2, 3, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 5], 6, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1]), (2, [0, 0, 1, 1, -1, -1])]⟩⟩

theorem h213 : Checked 10 true a213 :=
  .run [a211, a212] (by simp [h211, h212]) (by decide +kernel)

def a214 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h214 : Checked 10 true a214 :=
  .run [a210] (by simp [h210]) (by decide +kernel)

def a215 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 3], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h215 : Checked 10 true a215 :=
  .run [] (by simp []) (by decide +kernel)

def a216 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 2], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h216 : Checked 10 true a216 :=
  .run [] (by simp []) (by decide +kernel)

def a217 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 0], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h217 : Checked 10 true a217 :=
  .run [] (by simp []) (by decide +kernel)

def a218 : State :=
  ⟨1, 5, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(0, [-1, -1, 1, 1])]⟩⟩

theorem h218 : Checked 10 true a218 :=
  .run [a198, a197, a196, a187, a188, a189, a191, a195] (by simp [h198, h197, h196, h187, h188,
  h189, h191, h195]) (by decide +kernel)

def a219 : State :=
  ⟨1, 5, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1, 1])]⟩⟩

theorem h219 : Checked 10 true a219 :=
  .run [a206, a205] (by simp [h206, h205]) (by decide +kernel)

def a220 : State :=
  ⟨1, 5, [(1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(0, [-1, -1, 1, 1])]⟩⟩

theorem h220 : Checked 10 true a220 :=
  .run [a201, a202] (by simp [h201, h202]) (by decide +kernel)

def a221 : State :=
  ⟨2, 6, [(2, 5), (1, 4), (1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 4], 5, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1])]⟩⟩

theorem h221 : Checked 10 true a221 :=
  .run [] (by simp []) (by decide +kernel)

def a222 : State :=
  ⟨2, 4, [(2, 3), (1, 4), (1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1])]⟩⟩

theorem h222 : Checked 10 true a222 :=
  .run [] (by simp []) (by decide +kernel)

def a223 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1])]⟩⟩

theorem h223 : Checked 10 true a223 :=
  .run [] (by simp []) (by decide +kernel)

def a224 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h224 : Checked 10 true a224 :=
  .run [a223] (by simp [h223]) (by decide +kernel)

end TileGcdTen.One
