import Std

namespace TesseractNets

abbrev Cell := Int × Int × Int
def add (a b : Cell) : Cell := (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2)
def sub (a b : Cell) : Cell := (a.1-b.1, a.2.1-b.2.1, a.2.2-b.2.2)
def phi (a : Cell) : Int := a.1 + 2*a.2.1 + 4*a.2.2
def Face (a b : Cell) : Prop :=
  (a.1-b.1).natAbs + (a.2.1-b.2.1).natAbs + (a.2.2-b.2.2).natAbs = 1

instance (a b : Cell) : Decidable (Face a b) := by unfold Face; infer_instance

inductive Path (s : List Cell) : Cell → Cell → Prop where
  | stay {a} : a ∈ s → Path s a a
  | edge {a b} : a ∈ s → b ∈ s → Face a b → Path s a b
  | rev {a b} : Path s a b → Path s b a
  | join {a b c} : Path s a b → Path s b c → Path s a c

def Connected (s : List Cell) : Prop := ∀ a ∈ s, ∀ b ∈ s, Path s a b

variable {s t : List Cell} {a b : Cell}

theorem Path.weaken (h : Path s a b) (e : s ⊆ t) : Path t a b := by
  induction h with
  | stay x => exact .stay (e x)
  | edge x y f => exact .edge (e x) (e y) f
  | rev _ ih => exact .rev ih
  | join _ _ i j => exact .join i j

def move (v : Cell) (s : List Cell) := s.map (add v)

theorem Path.moveBy (h : Path s a b) (v : Cell) : Path (move v s) (add v a) (add v b) := by
  induction h with
  | stay x => exact .stay (List.mem_map_of_mem x)
  | edge x y f =>
    apply Path.edge (List.mem_map_of_mem x) (List.mem_map_of_mem y)
    simp only [Face, add] at *
    omega
  | rev _ ih => exact .rev ih
  | join _ _ i j => exact .join i j

theorem Connected.moveBy (h : Connected s) (v : Cell) : Connected (move v s) := by
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  exact (h i hi j hj).moveBy v

theorem Connected.glue (h : Connected s) (g : Connected t)
    (x : a ∈ s) (y : b ∈ t) (f : Face a b) : Connected (s ++ t) := by
  have l : s ⊆ s ++ t := fun _ e => List.mem_append_left _ e
  have r : t ⊆ s ++ t := fun _ e => List.mem_append_right _ e
  have root : ∀ i ∈ s ++ t, Path (s ++ t) a i := by
    intro i hi
    rcases List.mem_append.mp hi with u|u
    · exact (h a x i u).weaken l
    · exact .join (.edge (l x) (r y) f) ((g b y i u).weaken r)
  exact fun i hi j hj => .join (.rev (root i hi)) (root j hj)

def interval (n : Nat) := (List.range n).map Int.ofNat
structure Good (s : List Cell) (n : Nat) : Prop where
  connected : Connected s
  proj : (s.map phi).Perm (interval n)

variable {m n : Nat}

theorem Good.cell (h : Good s n) {i : Nat} (hi : i < n) :
    ∃ a ∈ s, phi a = (i : Int) :=
  List.mem_map.mp (h.proj.mem_iff.mpr (List.mem_map_of_mem (List.mem_range.mpr hi)))

theorem Good.size (h : Good s n) : s.length = n := by
  simpa [interval] using h.proj.length_eq

theorem Good.attach (h : Good s m) (g : Good t n) (hm : 0 < m) (hn : 0 < n) :
    ∃ v, Good (s ++ move v t) (m+n) := by
  obtain ⟨p,hp,ep⟩ := h.cell (i := m-1) (by omega)
  obtain ⟨q,hq,eq⟩ := g.cell (i := 0) hn
  let v := sub (add p (1,0,0)) q
  have ev : phi v = (m : Int) := by simp only [phi,v,sub,add] at *; omega
  refine ⟨v, h.connected.glue (g.connected.moveBy v) hp
    (b := add v q) (List.mem_map_of_mem hq) ?_, ?_⟩
  · simp only [Face,v,sub,add]; omega
  · have e : phi ∘ add v = (fun i : Int => (m : Int) + i) ∘ phi := by
      funext a
      simp only [Function.comp_apply, phi, add] at *
      omega
    rw [List.map_append, move, List.map_map, e, ← List.map_map]
    apply (h.proj.append (g.proj.map (fun i => (m : Int) + i))).trans
    simp [interval, List.range_add, Function.comp_def]

/-- One translation per input patch, preserving order and multiplicity. -/
inductive Placed : List (List Cell) → List Cell → Prop where
  | nil : Placed [] []
  | cons {ps s t} (v : Cell) : Placed ps t → Placed (s :: ps) (move v s ++ t)

theorem Placed.moveBy {ps} (h : Placed ps t) (v : Cell) : Placed ps (move v t) := by
  induction h with
  | nil => exact .nil
  | @cons ps s t u _ ih =>
    have e : add v ∘ add u = add (add v u) := by
      funext a
      simp [add, Int.add_assoc]
    simp only [move, List.map_append, List.map_map, e]
    exact .cons _ ih

theorem assemble (ps : List (List Cell)) (hn : 0 < n) (ne : ps ≠ [])
    (valid : ∀ s ∈ ps, Good s n) :
    ∃ t, Placed ps t ∧ Good t (n * ps.length) := by
  induction ps with
  | nil => contradiction
  | cons s ps ih =>
    have h := valid s (by simp)
    by_cases empty : ps = []
    · subst ps
      refine ⟨s, ?_, by simpa using h⟩
      have e : add (0,0,0) = id := by funext a; simp [add]
      simpa [move,e] using (Placed.cons (s := s) (0,0,0) .nil)
    obtain ⟨t,pt,gt⟩ := ih empty (fun a ha => valid a (by simp [ha]))
    obtain ⟨v,hv⟩ := h.attach gt hn (Nat.mul_pos hn (List.length_pos_iff.mpr empty))
    refine ⟨s ++ move v t, ?_, by simpa [Nat.mul_succ, Nat.add_comm] using hv⟩
    have e : move (0,0,0) s = s := by
      have k : add (0,0,0) = id := by funext a; simp [add]
      simp [move,k]
    simpa only [e] using (Placed.cons (s := s) (0,0,0) (pt.moveBy v))

def basis (n : Nat) (k : Cell) : Cell :=
  (n*k.1 - 2*k.2.1 - 4*k.2.2, k.2.1, k.2.2)

def Tiles (s : List Cell) (n : Nat) : Prop :=
  ∀ c : Cell, ∃ p ∈ s, ∃ k : Cell, add p (basis n k) = c ∧
    ∀ q ∈ s, ∀ j, add q (basis n j) = c → q = p ∧ j = k

theorem residue {p k c : Cell} (hp : 0 ≤ phi p) (hl : phi p < n)
    (e : add p (basis n k) = c) : phi c % n = phi p := by
  have a : phi c = phi p + n*k.1 := by
    subst c
    simp only [phi, add, basis]
    omega
  rw [a, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hp hl]

theorem Good.bounds (h : Good s n) (ha : a ∈ s) : 0 ≤ phi a ∧ phi a < n := by
  obtain ⟨i,hi,e⟩ := List.mem_map.mp (h.proj.mem_iff.mp
    (List.mem_map_of_mem (f := phi) ha))
  have := List.mem_range.mp hi
  change (i : Int) = phi a at e
  omega

theorem uniqueCell (nd : (s.map phi).Nodup) (ha : a ∈ s) (hb : b ∈ s)
    (e : phi a = phi b) : a = b := by
  induction s with
  | nil => contradiction
  | cons c s ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp ha with rfl|ha' <;> rcases List.mem_cons.mp hb with rfl|hb'
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_, hb', e.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_, ha', e⟩))
    · exact ih nd.2 ha' hb'

theorem Good.tiles (h : Good s n) (hn : 0 < n) : Tiles s n := by
  intro c
  have hn' : 0 < (n : Int) := by omega
  have lo := Int.emod_nonneg (phi c) (by omega : (n : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos (phi c) hn'
  obtain ⟨p,hp,ep⟩ := h.cell (i := (phi c % n).toNat) (by omega)
  let k : Cell := (phi c / n, c.2.1-p.2.1, c.2.2-p.2.2)
  have ek : add p (basis n k) = c := by
    have := Int.emod_add_mul_ediv (phi c) n
    simp only [k, phi, add, basis] at *
    exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
  refine ⟨p,hp,k,ek,?_⟩
  intro q hq j ej
  have eq := residue (h.bounds hq).1 (h.bounds hq).2 ej
  have nd : (s.map phi).Nodup := h.proj.nodup_iff.mpr
    (List.nodup_range.map Int.ofNat (by intro x y he; exact fun h => he (Int.ofNat.inj h)))
  have e : q = p := uniqueCell nd hq hp (by omega)
  subst q
  have mul : (n : Int) * j.1 = n * k.1 := by
    have ee := congrArg Prod.fst (ej.trans ek.symm)
    simp only [add, basis] at ej ek ee
    have ey := congrArg Prod.snd (ej.trans ek.symm)
    simp only [Prod.mk.injEq] at ey
    omega
  have ex := Int.eq_of_mul_eq_mul_left (by omega : (n : Int) ≠ 0) mul
  have ey := congrArg Prod.snd (ej.trans ek.symm)
  simp only [add, basis, Prod.mk.injEq] at ey
  exact ⟨rfl, Prod.ext ex (Prod.ext (by omega) (by omega))⟩

end TesseractNets
