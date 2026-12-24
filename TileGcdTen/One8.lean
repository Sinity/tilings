module

public import TileGcdTen.One7

/-!
# The search that contains the board, part 8 of 10

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.One

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a175 : State :=
  ⟨1, 6, [(1, 5), (1, 3), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 3], 5, ⟨0, [3, 2], [(1,
  [-2, -1, 1, 1, 1])]⟩⟩

theorem h175 : Checked 10 true a175 :=
  .run [] (by simp []) (by decide +kernel)

def a176 : State :=
  ⟨1, 5, [(1, 3), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, -1, 1,
  1, 1])]⟩⟩

theorem h176 : Checked 10 true a176 :=
  .run [a175] (by simp [h175]) (by decide +kernel)

def a177 : State :=
  ⟨1, 4, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, -1, 1, 1,
  1])]⟩⟩

theorem h177 : Checked 10 true a177 :=
  .run [a174, a173] (by simp [h174, h173]) (by decide +kernel)

def a178 : State :=
  ⟨1, 6, [(1, 5), (1, 2), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 2], 5, ⟨0, [3, 2], [(1,
  [-2, -1, 1, 1, 1])]⟩⟩

theorem h178 : Checked 10 true a178 :=
  .run [] (by simp []) (by decide +kernel)

def a179 : State :=
  ⟨1, 5, [(1, 2), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, -1, 1,
  1, 1])]⟩⟩

theorem h179 : Checked 10 true a179 :=
  .run [a178] (by simp [h178]) (by decide +kernel)

def a180 : State :=
  ⟨1, 3, [(1, 2), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, -1, 1,
  1, 1])]⟩⟩

theorem h180 : Checked 10 true a180 :=
  .run [a179] (by simp [h179]) (by decide +kernel)

def a181 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], []⟩⟩

theorem h181 : Checked 10 true a181 :=
  .run [a168] (by simp [h168]) (by decide +kernel)

def a182 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 1], 5, ⟨0, [3, 2], []⟩⟩

theorem h182 : Checked 10 true a182 :=
  .run [] (by simp []) (by decide +kernel)

def a183 : State :=
  ⟨0, 6, [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 2], 5, ⟨0, [3, 2], []⟩⟩

theorem h183 : Checked 10 true a183 :=
  .run [a164] (by simp [h164]) (by decide +kernel)

def a184 : State :=
  ⟨1, 2, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(1, [-2, -1, 1, 1,
  1])]⟩⟩

theorem h184 : Checked 10 true a184 :=
  .run [a177, a176, a180] (by simp [h177, h176, h180]) (by decide +kernel)

def a185 : State :=
  ⟨3, 4, [(2, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1]), (1, [0, 1, 1, -1, -1])]⟩⟩

theorem h185 : Checked 10 true a185 :=
  .run [] (by simp []) (by decide +kernel)

def a186 : State :=
  ⟨2, 7, [(2, 6), (2, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 4, 4], 5, ⟨0, [3, 2],
  [(0, [-1, -1, 1, 1])]⟩⟩

theorem h186 : Checked 10 true a186 :=
  .run [] (by simp []) (by decide +kernel)

def a187 : State :=
  ⟨2, 6, [(2, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 1], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h187 : Checked 10 true a187 :=
  .run [] (by simp []) (by decide +kernel)

def a188 : State :=
  ⟨2, 6, [(2, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 3], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h188 : Checked 10 true a188 :=
  .run [] (by simp []) (by decide +kernel)

def a189 : State :=
  ⟨2, 6, [(2, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h189 : Checked 10 true a189 :=
  .run [a186, a185] (by simp [h186, h185]) (by decide +kernel)

def a190 : State :=
  ⟨2, 6, [(2, 5), (2, 4), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 4], 5, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1])]⟩⟩

theorem h190 : Checked 10 true a190 :=
  .run [] (by simp []) (by decide +kernel)

def a191 : State :=
  ⟨2, 5, [(2, 4), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h191 : Checked 10 true a191 :=
  .run [a190] (by simp [h190]) (by decide +kernel)

def a192 : State :=
  ⟨3, 4, [(2, 3), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1]), (1, [0, 1, 1, -2])]⟩⟩

theorem h192 : Checked 10 true a192 :=
  .run [] (by simp []) (by decide +kernel)

def a193 : State :=
  ⟨2, 6, [(2, 5), (2, 3), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 4], 5, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1])]⟩⟩

theorem h193 : Checked 10 true a193 :=
  .run [] (by simp []) (by decide +kernel)

def a194 : State :=
  ⟨2, 5, [(2, 4), (2, 3), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1])]⟩⟩

theorem h194 : Checked 10 true a194 :=
  .run [] (by simp []) (by decide +kernel)

def a195 : State :=
  ⟨2, 4, [(2, 3), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h195 : Checked 10 true a195 :=
  .run [a193, a192, a194] (by simp [h193, h192, h194]) (by decide +kernel)

def a196 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 4], 5, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h196 : Checked 10 true a196 :=
  .run [] (by simp []) (by decide +kernel)

def a197 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 3], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h197 : Checked 10 true a197 :=
  .run [] (by simp []) (by decide +kernel)

def a198 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0, 0], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h198 : Checked 10 true a198 :=
  .run [] (by simp []) (by decide +kernel)

def a199 : State :=
  ⟨2, 6, [(1, 5), (1, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1,
  1, 1])]⟩⟩

theorem h199 : Checked 10 true a199 :=
  .run [] (by simp []) (by decide +kernel)

end TileGcdTen.One
