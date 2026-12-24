module

public import TileGcdTen.One9

/-!
# The search that contains the board, part 10 of 10

Written by `computations/tile-gcd/scripts/plan.sh`.
-/

@[expose] public section

namespace TileGcdTen.One

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def a225 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h225 : Checked 10 true a225 :=
  .run [a221, a222] (by simp [h221, h222]) (by decide +kernel)

def a226 : State :=
  ⟨1, 5, [(1, 4), (1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h226 : Checked 10 true a226 :=
  .run [] (by simp []) (by decide +kernel)

def a227 : State :=
  ⟨1, 4, [(1, 3), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1, 1])]⟩⟩

theorem h227 : Checked 10 true a227 :=
  .run [a226, a225, a224] (by simp [h226, h225, h224]) (by decide +kernel)

def a228 : State :=
  ⟨2, 5, [(1, 4), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h228 : Checked 10 true a228 :=
  .run [] (by simp []) (by decide +kernel)

def a229 : State :=
  ⟨2, 3, [(1, 4), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h229 : Checked 10 true a229 :=
  .run [a228] (by simp [h228]) (by decide +kernel)

def a230 : State :=
  ⟨1, 6, [(1, 5), (1, 4), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4, 4], 5, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1])]⟩⟩

theorem h230 : Checked 10 true a230 :=
  .run [] (by simp []) (by decide +kernel)

def a231 : State :=
  ⟨1, 5, [(1, 4), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h231 : Checked 10 true a231 :=
  .run [a230] (by simp [h230]) (by decide +kernel)

def a232 : State :=
  ⟨1, 5, [(1, 4), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h232 : Checked 10 true a232 :=
  .run [] (by simp []) (by decide +kernel)

def a233 : State :=
  ⟨2, 5, [(2, 4), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1])]⟩⟩

theorem h233 : Checked 10 true a233 :=
  .run [] (by simp []) (by decide +kernel)

def a234 : State :=
  ⟨2, 5, [(2, 4), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 0], 4, ⟨0, [3, 2], [(0,
  [-1, -1, 1, 1])]⟩⟩

theorem h234 : Checked 10 true a234 :=
  .run [] (by simp []) (by decide +kernel)

def a235 : State :=
  ⟨2, 4, [(1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h235 : Checked 10 true a235 :=
  .run [a234, a233] (by simp [h234, h233]) (by decide +kernel)

def a236 : State :=
  ⟨2, 3, [(1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h236 : Checked 10 true a236 :=
  .run [a235] (by simp [h235]) (by decide +kernel)

def a237 : State :=
  ⟨1, 4, [(1, 3), (1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1,
  1])]⟩⟩

theorem h237 : Checked 10 true a237 :=
  .run [a236] (by simp [h236]) (by decide +kernel)

def a238 : State :=
  ⟨1, 3, [(1, 2), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3], 4, ⟨0, [3, 2], [(0, [-1, -1, 1, 1])]⟩⟩

theorem h238 : Checked 10 true a238 :=
  .run [a232, a229, a231, a237] (by simp [h232, h229, h231, h237]) (by decide +kernel)

def a239 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 2], 4, ⟨0, [3, 2], []⟩⟩

theorem h239 : Checked 10 true a239 :=
  .run [a138, a145, a139, a147, a146] (by simp [h138, h145, h139, h147, h146]) (by decide +kernel)

def a240 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 3], 4, ⟨0, [3, 2], []⟩⟩

theorem h240 : Checked 10 true a240 :=
  .run [a163, a162, a161, a152, a160, a159] (by simp [h163, h162, h161, h152, h160, h159])
  (by decide +kernel)

def a241 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 1], 4, ⟨0, [3, 2], []⟩⟩

theorem h241 : Checked 10 true a241 :=
  .run [a127, a137, a136, a135] (by simp [h127, h137, h136, h135]) (by decide +kernel)

def a242 : State :=
  ⟨0, 5, [(0, 4), (0, 3), (0, 2), (0, 1)], [0, 1, 2, 3, 4], 5, ⟨0, [3, 2], []⟩⟩

theorem h242 : Checked 10 true a242 :=
  .run [a182, a183, a166, a181, a184] (by simp [h182, h183, h166, h181, h184]) (by decide +kernel)

def a243 : State :=
  ⟨0, 4, [(0, 3), (0, 2), (0, 1)], [0, 1, 2, 1], 3, ⟨0, [3, 2], []⟩⟩

theorem h243 : Checked 10 true a243 :=
  .run [a76, a75, a74, a92, a93] (by simp [h76, h75, h74, h92, h93]) (by decide +kernel)

def a244 : State :=
  ⟨0, 4, [(0, 3), (0, 2), (0, 1)], [0, 1, 2, 2], 3, ⟨0, [3, 2], []⟩⟩

theorem h244 : Checked 10 true a244 :=
  .run [a125, a96, a97, a126, a124] (by simp [h125, h96, h97, h126, h124]) (by decide +kernel)

def a245 : State :=
  ⟨0, 3, [(0, 2), (0, 1)], [0, 1, 1], 2, ⟨0, [3, 2], []⟩⟩

theorem h245 : Checked 10 true a245 :=
  .run [a73, a17, a4, a18, a72] (by simp [h73, h17, h4, h18, h72]) (by decide +kernel)

theorem all : Checked 10 true start :=
  .run [a245, a243, a244, a241, a239, a240, a242, a218, a220, a219, a217, a216, a215, a214, a213,
  a227, a238] (by simp [h245, h243, h244, h241, h239, h240, h242, h218, h220, h219, h217, h216,
  h215, h214, h213, h227, h238]) (by decide +kernel)

end TileGcdTen.One
