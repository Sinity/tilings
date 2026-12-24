module

@[expose] public section

/-!
# The search over level graphs

Everything here is computable and is evaluated by the kernel. Its meaning is
stated and proved in `TileGcd.Net`. Names of levels are natural numbers in the
order of discovery, `cls` lists their residue classes, and an edge `(a, b)`
with `a < b` is a tile whose two horizontal sides lie on the levels `a`, `b`.
-/

namespace TileGcd.Search

/-- `a = 0`, without going through instances. The search uses `Int.add`,
`Nat.beq` and `cond` directly for the same reason: the kernel has to unfold
every instance each time. -/
def z0 : Int → Bool
  | .ofNat n => Nat.beq n 0
  | .negSucc _ => false

/-- Add `a` at index `i`. -/
def bump : List Int → Nat → Int → List Int
  | [], 0, a => [a]
  | [], i + 1, a => 0 :: bump [] i a
  | b :: r, 0, a => Int.add b a :: r
  | b :: r, i + 1, a => b :: bump r i a

def scl (b : Int) : List Int → List Int
  | [] => []
  | y :: s => Int.mul b y :: scl b s

/-- The combination `a * r + b * s`. -/
def comb (a b : Int) : List Int → List Int → List Int
  | [], s => scl b s
  | x :: r, [] => Int.mul a x :: comb a b r []
  | x :: r, y :: s => Int.add (Int.mul a x) (Int.mul b y) :: comb a b r s

def coef : List Int → Nat → Int
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: r, i + 1 => coef r i

def nrmGo (m : Int) : List Int → List Int
  | [] => []
  | a :: r => Int.emod a m :: nrmGo m r

/-- Reduce the entries modulo `m`; nothing happens for `m = 0`. -/
def nrm (m : Nat) (r : List Int) : List Int :=
  match m with
  | 0 => r
  | k + 1 => nrmGo (Int.ofNat (k + 1)) r

def isZero : List Int → Bool
  | [] => true
  | a :: r => cond (z0 a) (isZero r) false

/-- Eliminate the pivots of `rows` from `x`. -/
def red (m : Nat) : List (Nat × List Int) → List Int → List Int
  | [], x => x
  | jr :: rows, x =>
    cond (z0 (coef x jr.1)) (red m rows x)
      (red m rows (nrm m (comb (coef jr.2 jr.1) (Int.neg (coef x jr.1)) x jr.2)))

/-- Index of a nonzero entry of least absolute value. -/
def pivGo : List Int → Nat → Nat → Nat → Nat
  | [], _, _, j => j
  | a :: r, i, best, j =>
    cond (cond (z0 a) false (cond (Nat.beq best 0) true (Nat.blt a.natAbs best)))
      (pivGo r (Nat.succ i) a.natAbs i) (pivGo r (Nat.succ i) best j)

def piv (x : List Int) : Nat := pivGo x 0 0 0

def oddPrimes : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- Knowledge about the prime: its value or `0`, a list of excluded values,
and linear relations between the residues of the classes. -/
structure Know where
  m : Nat
  ex : List Nat
  rows : List (Nat × List Int)

/-- Add a relation. If the pivot could vanish modulo an unknown prime, branch. -/
def addKnown (m : Nat) (ex : List Nat) (rows : List (Nat × List Int)) (x : List Int) : Know :=
  let y := red m rows (nrm m x)
  if coef y (piv y) % (m : Int) == 0 then ⟨m, ex, rows⟩ else ⟨m, ex, rows ++ [(piv y, y)]⟩

def add (s : Know) (x : List Int) : List Know :=
  if s.m == 0 then
    let y := red 0 s.rows x
    let a := (coef y (piv y)).natAbs
    if a == 0 then [s]
    else if (614889782588491410 ^ 12) % a == 0 then
      let new := oddPrimes.filter fun q => a % q == 0 && !s.ex.contains q
      ⟨0, new ++ s.ex, s.rows ++ [(piv y, y)]⟩ :: new.map fun q => addKnown q s.ex s.rows x
    else [s]
  else [addKnown s.m s.ex s.rows x]

/-- The difference of two unit rows. -/
def diff (a b : Nat) : List Int := bump (bump [] a 1) b (-1)

/-- All ordered pairs of entries below `c`. -/
def anyPair (c : Nat) (f : Nat → Nat → Bool) : Bool :=
  (List.range c).any fun a => (List.range a).any fun b => f a b

/-- Two classes are forced to have the same residue. -/
def clash (c : Nat) (s : Know) : Bool :=
  anyPair c fun a b => isZero (red s.m s.rows (nrm s.m (diff a b)))

/-- The weight of an edge: the board itself counts negatively. -/
def wt (bat : Bool) (e : Nat × Nat) : Int :=
  cond (bat && Nat.beq e.1 0 && Nat.beq e.2 1) (Int.negSucc 0) (Int.ofNat 1)

/-- The relation expressing the flow into the levels selected by `P`. -/
def flow (bat : Bool) (P : Nat → Bool) (f : Nat → Nat) : List (Nat × Nat) → List Int
  | [] => []
  | e :: E =>
    let r := cond (P e.1)
      (bump (bump (flow bat P f E) (f e.2) (wt bat e)) (f e.1) (Int.neg (wt bat e)))
      (flow bat P f E)
    cond (P e.2) (bump (bump r (f e.1) (wt bat e)) (f e.2) (Int.neg (wt bat e))) r

def cl : List Nat → Nat → Nat
  | [], _ => 0
  | y :: _, 0 => y
  | _ :: cls, i + 1 => cl cls i

/-- The exact relations between the levels of a complete graph. -/
def realRows (bat : Bool) (E : List (Nat × Nat)) (cls : List Nat) :
    List Nat → List (Nat × List Int) → List (Nat × List Int)
  | [], rows => rows
  | x :: xs, rows =>
    realRows bat E cls xs (addKnown 0 [] rows (flow bat (fun i => Nat.beq (cl cls i) x) id E)).rows

/-- A complete graph is impossible: two levels coincide or two edges have the
same length. -/
def dead (bat : Bool) (E : List (Nat × Nat)) (cls : List Nat) (c : Nat) : Bool :=
  let rows := realRows bat E cls (List.range c) []
  (anyPair cls.length fun a b => isZero (red 0 rows (diff a b))) ||
  (E.any fun e => E.any fun f => (e != f) &&
    (isZero (red 0 rows (comb 1 1 (diff e.1 e.2) (diff f.1 f.2))) ||
     isZero (red 0 rows (comb 1 (-1) (diff e.1 e.2) (diff f.1 f.2)))))

def mx (a b : Nat) : Nat := cond (Nat.ble a b) b a

def deg (E : List (Nat × Nat)) (i : Nat) : Nat :=
  match E with
  | [] => 0
  | e :: E => Nat.add (cond (Nat.beq e.1 i) 1 (cond (Nat.beq e.2 i) 1 0)) (deg E i)

/-- Number of ends that the levels of class `x` need at least. -/
def needIn (E : List (Nat × Nat)) (x : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | y :: cls, i => cond (Nat.beq y x)
    (Nat.add (mx 2 (deg E i)) (needIn E x cls (Nat.succ i))) (needIn E x cls (Nat.succ i))

def need (E : List (Nat × Nat)) (cls : List Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => Nat.add (mx 3 (needIn E c cls 0)) (need E cls c)

/-- Level `v` is being explored; its adjacency to the levels below `u` is
settled. The number of ends is only checked again after a change (`chk`). The value `true` means
that no level graph with at most `K` edges extends the given one. When the fuel runs
out the value is taken from `f`. -/
def go (K : Nat) (bat : Bool)
    (f : Nat → Nat → List (Nat × Nat) → List Nat → Nat → Know → Bool) :
    Nat → Bool → Nat → Nat → List (Nat × Nat) → List Nat → Nat → Know → Bool
  | 0, _, v, u, E, cls, c, s => f v u E cls c s
  | k + 1, chk, v, u, E, cls, c, s =>
    cond (cond chk (Nat.blt (Nat.mul 2 K) (need E cls c)) false) true
    (cond (Nat.beq v cls.length)
      (dead bat E cls c &&
      (List.range (c + 1)).all fun x => (List.range (mx c (x + 1) + 1)).all fun x' =>
        cond (Nat.beq x x') true (go K bat f k true v (v + 2) ((v, v + 1) :: E) (cls ++ [x, x'])
          (mx (mx c (x + 1)) (x' + 1)) s))
    (cond (Nat.blt u cls.length)
      (go K bat f k false v (u + 1) E cls c s &&
      cond (Nat.beq (cl cls v) (cl cls u)) true (go K bat f k true v (u + 1) ((v, u) :: E) cls c s))
      (((List.range (c + 1)).all fun x => cond (Nat.beq x (cl cls v)) true
        (go K bat f k true v (cls.length + 1) ((v, cls.length) :: E) (cls ++ [x])
          (mx c (x + 1)) s)) &&
      ((add s (flow bat (fun i => Nat.beq i v) (cl cls) E)).all fun s' =>
        clash c s' || go K bat f k false (v + 1) (v + 2) E cls c s'))))

/-- A number that depends on the state, used to cut the search into parts. -/
def hashE : List (Nat × Nat) → Nat → Nat
  | [], h => h
  | e :: E, h => hashE E (Nat.add (Nat.mul h 7) (Nat.add (Nat.mul 3 e.1) e.2))

def hashC : List Nat → Nat → Nat
  | [], h => h
  | x :: cls, h => hashC cls (Nat.add (Nat.mul h 5) x)

/-- Part `i` of `M`: explore to depth `d`, and continue only from the states
whose number is `i` modulo `M`. -/
def part (K : Nat) (bat : Bool) (d M i : Nat) : Bool :=
  go K bat (fun v u E cls c s =>
      cond (Nat.beq (Nat.mod (hashE E (hashC cls 1)) M) i)
        (go K bat (fun _ _ _ _ _ _ => false) 100 true v u E cls c s) true)
    d true 0 2 [(0, 1)] [0, 1] 2 ⟨0, [2], []⟩

end TileGcd.Search
