module

public import TileGcd.Search

/-!
# The search for primes greater than three

This is the search `go` of `TileGcd.Search` with two more reasons to stop. The test `heavy` finds
graphs that are excluded by the area of the board, and a state in a given list is left to another
run. In this way the search is cut into runs that the kernel can evaluate one after another;
`Checked` puts them together.
-/

@[expose] public section

namespace TileGcdTen

open TileGcd.Search

deriving instance DecidableEq for Know

/-- The arguments of the search that change. -/
structure State where
  v : Nat
  u : Nat
  E : List (Nat × Nat)
  cls : List Nat
  c : Nat
  s : Know
deriving DecidableEq

/-- The distance of two numbers. -/
def dist (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

/-- If the class `x` has the height `cl h x`, then the ends of the board differ by three, and the
ends of each tile by at most one. -/
def fits (h : List Nat) (E : List (Nat × Nat)) (cls : List Nat) : Bool :=
  Nat.beq (dist (cl h (cl cls 0)) (cl h (cl cls 1))) 3 &&
    E.all fun e ↦ (Nat.beq e.1 0 && Nat.beq e.2 1) ||
      Nat.ble (dist (cl h (cl cls e.1)) (cl h (cl cls e.2))) 1

/-- The graph contains the board, has `K` edges, and its tiles have at least the total side `3 * n`,
where `n` is the side of the board. -/
def heavy (K : Nat) (bat : Bool) (E : List (Nat × Nat)) (cls : List Nat) : Bool :=
  bat && (Nat.beq E.length K && (fits [0, 3, 1, 2] E cls || fits [0, 3, 2, 1] E cls))

/-- The state is in the list `L`. -/
def known (L : List State) (v u : Nat) (E : List (Nat × Nat)) (cls : List Nat) (c : Nat)
    (s : Know) : Bool :=
  L.any fun a ↦ Nat.beq a.v v && (Nat.beq a.u u && decide (a = ⟨v, u, E, cls, c, s⟩))

/-- The search with the additional tests `heavy` and `known`. The first argument after `L` bounds
the depth. The value `true` means that no level graph with at most `K` edges extends the given one,
if this holds for the states in `L` and the total side of the tiles is less than `3 * n`. -/
def goTen (K : Nat) (bat : Bool) (L : List State) :
    Nat → Bool → Nat → Nat → List (Nat × Nat) → List Nat → Nat → Know → Bool
  | 0, _, _, _, _, _, _, _ => false
  | k + 1, chk, v, u, E, cls, c, s =>
    cond (known L v u E cls c s) true
    (cond (cond chk (Nat.blt (Nat.mul 2 K) (need E cls c)) false) true
    (cond (Nat.beq v cls.length)
      (heavy K bat E cls || (dead bat E cls c &&
      (List.range (c + 1)).all fun x ↦ (List.range (mx c (x + 1) + 1)).all fun x' ↦
        cond (Nat.beq x x') true (goTen K bat L k true v (v + 2) ((v, v + 1) :: E) (cls ++ [x, x'])
          (mx (mx c (x + 1)) (x' + 1)) s)))
    (cond (Nat.blt u cls.length)
      (goTen K bat L k false v (u + 1) E cls c s &&
      cond (Nat.beq (cl cls v) (cl cls u)) true
        (goTen K bat L k true v (u + 1) ((v, u) :: E) cls c s))
      (((List.range (c + 1)).all fun x ↦ cond (Nat.beq x (cl cls v)) true
        (goTen K bat L k true v (cls.length + 1) ((v, cls.length) :: E) (cls ++ [x])
          (mx c (x + 1)) s)) &&
      ((add s (flow bat (fun i ↦ Nat.beq i v) (cl cls) E)).all fun s' ↦
        clash c s' || goTen K bat L k false (v + 1) (v + 2) E cls c s')))))

/-- The search from the state `a`, without the states in `L`. -/
def run (K : Nat) (bat : Bool) (L : List State) (a : State) : Bool :=
  goTen K bat L 100 true a.v a.u a.E a.cls a.c a.s

/-- The search from a state succeeds, if it is put together from several runs. -/
inductive Checked (K : Nat) (bat : Bool) : State → Prop
  | run {a : State} (L : List State) (hL : ∀ b ∈ L, Checked K bat b) (h : run K bat L a = true) :
    Checked K bat a

/-- The first state: one edge, and the prime is neither two nor three. -/
def start : State := ⟨0, 2, [(0, 1)], [0, 1], 2, ⟨0, [3, 2], []⟩⟩

end TileGcdTen
