module

public meta import TileGcdTen.Search

/-!
Writes the files `TileGcdTen/Zero*.lean` and `TileGcdTen/One*.lean`: the search is cut into runs of
at most `lim` states. Usage: `computations/tile-gcd/scripts/plan.sh`.
-/

open TileGcdTen TileGcd.Search

meta section

instance : Inhabited State := ⟨start⟩

/-- The states that the search visits directly after a state. -/
def children (K : Nat) (bat : Bool) (chk : Bool) (a : State) : Array (Bool × State) := Id.run do
  let ⟨v, u, E, cls, c, s⟩ := a
  let mut r := #[]
  if chk && 2 * K < need E cls c then return r
  if v == cls.length then
    if heavy K bat E cls then return r
    if !dead bat E cls c then panic! "a graph survives"
    for x in List.range (c + 1) do
      for x' in List.range (mx c (x + 1) + 1) do
        if x != x' then
          r := r.push (true, ⟨v, v + 2, (v, v + 1) :: E, cls ++ [x, x'],
            mx (mx c (x + 1)) (x' + 1), s⟩)
  else if u < cls.length then
    r := r.push (false, ⟨v, u + 1, E, cls, c, s⟩)
    if cl cls v != cl cls u then r := r.push (true, ⟨v, u + 1, (v, u) :: E, cls, c, s⟩)
  else
    for x in List.range (c + 1) do
      if x != cl cls v then
        r := r.push (true, ⟨v, cls.length + 1, (v, cls.length) :: E, cls ++ [x], mx c (x + 1), s⟩)
    for s' in add s (flow bat (fun i ↦ Nat.beq i v) (cl cls) E) do
      if !clash c s' then r := r.push (false, ⟨v + 1, v + 2, E, cls, c, s'⟩)
  return r

/-- A run: its first state, the runs it needs, and the number of its states. -/
abbrev Run := State × List Nat × Nat

/-- Number of states below `a` in the same run, and the runs that are needed. -/
partial def plan (K : Nat) (bat : Bool) (lim : Nat) (chk : Bool) (a : State) :
    StateM (Array Run) (Nat × List Nat) := do
  let mut parts := #[]
  for (chk', b) in children K bat chk a do
    parts := parts.push (b, ← plan K bat lim chk' b)
  let mut total := parts.foldl (fun n q ↦ n + q.2.1) 1
  while total > lim do
    let mut j := 0
    for i in [0:parts.size] do
      if parts[i]!.2.1 > parts[j]!.2.1 then j := i
    let (b, n, L) := parts[j]!
    let k := (← get).size
    modify (·.push (b, L, n))
    parts := parts.set! j (b, 1, [k])
    total := total - n + 1
  return (total, parts.foldl (fun L q ↦ L ++ q.2.2) [])

/-- Break a term into lines of at most 100 characters. The sign `~` stands for a space at which the
line is not broken. -/
def wrap (indent : String) (text : String) : String := Id.run do
  let mut out := ""
  let mut line := indent
  for w in text.splitOn " " do
    if line.length + w.length + 1 > 100 then
      out := out ++ line.trimAsciiEnd.toString ++ "\n"
      line := indent
    line := line ++ w ++ " "
  return (out ++ line.trimAsciiEnd.toString ++ "\n").replace "~" " "

def write (name : String) (K : Nat) (bat : Bool) (lim perFile : Nat) (prev : String) :
    IO String := do
  let ((n, L), runs) := (plan K bat lim true start).run #[]
  let runs := runs.push (start, L, n)
  IO.println s!"{name}: {runs.size} runs, largest {runs.foldl (fun m r ↦ max m r.2.2) 0}, {
    runs.foldl (fun m r ↦ m + r.2.2) 0} states, most needed {
    runs.foldl (fun m r ↦ max m r.2.1.length) 0}"
  let what := if bat then "that contains the board" else "without the board"
  let mut before := prev
  let files := (runs.size + perFile - 1) / perFile
  for f in [0:files] do
    let mut out := s!"module\n\npublic import {before}\n\n/-!\n# The search {what}, part {
      f + 1} of {files}\n\nWritten by `computations/tile-gcd/scripts/plan.sh`.\n-/\n\n@[expose] public section\n\n" ++
      s!"namespace TileGcdTen.{name}\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    for i in [f * perFile : min runs.size ((f + 1) * perFile)] do
      let (a, L, _) := runs[i]!
      if i + 1 < runs.size then
        let t := s!"⟨{a.v}, {a.u}, {a.E}, {a.cls}, {a.c}, ⟨{a.s.m}, {a.s.ex}, {a.s.rows}⟩⟩"
        out := out ++ s!"\ndef a{i} : State :=\n" ++ wrap "  " t
      let goal := if i + 1 < runs.size then s!"a{i}" else "start"
      let nm := if i + 1 < runs.size then s!"h{i}" else "all"
      out := out ++ s!"\ntheorem {nm} : Checked {K} {bat} {goal} :=\n" ++
        wrap "  " (s!".run {L.map fun j ↦ s!"a{j}"} (by simp [{
          ", ".intercalate (L.map fun j ↦ s!"h{j}")}]) (by~decide~+kernel)")
    out := out ++ s!"\nend TileGcdTen.{name}\n"
    before := s!"TileGcdTen.{name}{f + 1}"
    IO.FS.writeFile s!"TileGcdTen/{name}{f + 1}.lean" out
  return before

end

#eval do
  let z ← write "Zero" 9 false 3000 25 "TileGcdTen.Search"
  discard <| write "One" 10 true 3000 25 z
