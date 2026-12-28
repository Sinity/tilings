import Std

/- Integer cells, indexed by lower left corners. Bounds are inclusive. -/
namespace Tiler28

structure Tile where
  x : Int
  y : Int
  s : Int
  pos : 0 < s

def Holds (t : Tile) (x y : Int) : Prop :=
  t.x ≤ x ∧ x < t.x + t.s ∧ t.y ≤ y ∧ y < t.y + t.s

structure Plane where
  atCell : Int → Int → Tile
  covers : ∀ x y, Holds (atCell x y) x y
  unique : ∀ {i j x y}, Holds i x y → Holds j x y → i = j

def Near (x y u v : Int) : Prop :=
  (x = u ∧ (y+1 = v ∨ v+1 = y)) ∨ (y = v ∧ (x+1 = u ∨ u+1 = x))

structure Patch (P : Plane) (r : Int) where
  mem : Tile → Prop
  closed : ∀ {x y u v}, mem (P.atCell x y) → Near x y u v →
    (P.atCell u v).s < r → mem (P.atCell u v)
  l : Int
  b : Int
  h : Int
  t : Int
  bound : ∀ {x y}, mem (P.atCell x y) → l ≤ x ∧ x ≤ h ∧ b ≤ y ∧ y ≤ t
  left : ∃ y, mem (P.atCell l y)
  right : ∃ y, mem (P.atCell h y)
  bottom : ∃ x, mem (P.atCell x b)
  top : ∃ x, mem (P.atCell x t)

variable {P : Plane} {r : Int}

theorem outside (C : Patch P r) {x y u v : Int}
    (m : C.mem (P.atCell x y)) (n : Near x y u v)
    (out : u < C.l ∨ C.h < u ∨ v < C.b ∨ C.t < v) :
    r ≤ (P.atCell u v).s ∧ ¬ C.mem (P.atCell u v) := by
  have no : ¬ C.mem (P.atCell u v) := fun a => by
    have := C.bound a
    omega
  exact ⟨Int.le_of_not_gt (fun a => no (C.closed m n a)), no⟩

def Corner (C : Patch P r) (i : Tile) : Prop :=
  ∃ a b : Bool, Holds i (if a then C.l-1 else C.h+1) (if b then C.b-1 else C.t+1)

theorem corner (C : Patch P r) (w : C.h-C.l+1 < r) (h : C.t-C.b+1 < r)
    {i : Tile} (big : r ≤ i.s) {x y : Int} (hit : Holds i x y)
    (hx : C.l-1 ≤ x ∧ x ≤ C.h+1) (hy : C.b-1 ≤ y ∧ y ≤ C.t+1) :
    Corner C i := by
  unfold Holds at hit
  refine ⟨decide (i.x ≤ C.l-1), decide (i.y ≤ C.b-1), ?_⟩
  simp only [decide_eq_true_eq, Holds]
  split <;> split <;> omega

private theorem four (C : Patch P r) {a b c d e : Tile}
    (ha : Corner C a) (hb : Corner C b) (hc : Corner C c) (hd : Corner C d)
    (he : Corner C e) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    e = a ∨ e = b ∨ e = c ∨ e = d := by
  obtain ⟨i,j,A⟩ := ha
  obtain ⟨k,l,B⟩ := hb
  obtain ⟨m,n,D⟩ := hc
  obtain ⟨o,p,F⟩ := hd
  obtain ⟨q,s,G⟩ := he
  let code (u v : Bool) : Nat := (if u then 2 else 0) + (if v then 1 else 0)
  have inj : ∀ u v x y, code u v = code x y → u = x ∧ v = y := by decide
  have lim : ∀ u v, code u v ≤ 3 := by decide
  have eq {u v x y : Bool} {I J : Tile}
      (a' : Holds I (if u then C.l-1 else C.h+1) (if v then C.b-1 else C.t+1))
      (b' : Holds J (if x then C.l-1 else C.h+1) (if y then C.b-1 else C.t+1))
      (z : code u v = code x y) : I = J := by
    obtain ⟨rfl,rfl⟩ := inj _ _ _ _ z
    exact P.unique a' b'
  have h₁ := mt (eq A B) ab
  have h₂ := mt (eq A D) ac
  have h₃ := mt (eq A F) ad
  have h₄ := mt (eq B D) bc
  have h₅ := mt (eq B F) bd
  have h₆ := mt (eq D F) cd
  have := lim i j
  have := lim k l
  have := lim m n
  have := lim o p
  have := lim q s
  have z : code q s = code i j ∨ code q s = code k l ∨
      code q s = code m n ∨ code q s = code o p := by omega
  rcases z with z|z|z|z
  · exact .inl (eq G A z)
  · exact .inr (.inl (eq G B z))
  · exact .inr (.inr (.inl (eq G D z)))
  · exact .inr (.inr (.inr (eq G F z)))

/-- The four supporting cells force every cell in the box below threshold. -/
theorem noLarge (C : Patch P r) (w : C.h-C.l+1 < r) (h : C.t-C.b+1 < r)
    {x y : Int} (hx : C.l ≤ x ∧ x ≤ C.h) (hy : C.b ≤ y ∧ y ≤ C.t) :
    (P.atCell x y).s < r := by
  obtain ⟨a,A⟩ := C.left
  obtain ⟨b,B⟩ := C.right
  obtain ⟨c,D⟩ := C.bottom
  obtain ⟨d,F⟩ := C.top
  have ba := C.bound A
  have bb := C.bound B
  have bc := C.bound D
  have bd := C.bound F
  obtain ⟨la,na⟩ := outside C A (u := C.l-1) (v := a) (by unfold Near; omega) (by omega)
  obtain ⟨lb,nb⟩ := outside C B (u := C.h+1) (v := b) (by unfold Near; omega) (by omega)
  obtain ⟨lc,nc⟩ := outside C D (u := c) (v := C.b-1) (by unfold Near; omega) (by omega)
  obtain ⟨ld,nd⟩ := outside C F (u := d) (v := C.t+1) (by unfold Near; omega) (by omega)
  have L := P.covers (C.l-1) a
  have R := P.covers (C.h+1) b
  have B' := P.covers c (C.b-1)
  have T := P.covers d (C.t+1)
  have ca := corner C w h la L (by omega) (by omega)
  have cb := corner C w h lb R (by omega) (by omega)
  have cc := corner C w h lc B' (by omega) (by omega)
  have cd := corner C w h ld T (by omega) (by omega)
  have avoid {u v i j} (no : ¬ C.mem (P.atCell u v)) (m : C.mem (P.atCell i j)) :
      ¬ Holds (P.atCell u v) i j := fun z => no ((P.unique z (P.covers i j)).symm ▸ m)
  have al := avoid na A
  have ar := avoid nb B
  have ab := avoid nc D
  have at' := avoid nd F
  have Z := P.covers x y
  apply Int.lt_of_not_ge
  intro big
  have ce := corner C w h big Z (by omega) (by omega)
  unfold Holds at L R B' T al ar ab at' Z
  have e := four C ca cb cc cd ce
    (by intro eq; rw [eq] at L al; omega)
    (by intro eq; rw [eq] at L al; omega)
    (by intro eq; rw [eq] at L al; omega)
    (by intro eq; rw [eq] at R ar; omega)
    (by intro eq; rw [eq] at R ar; omega)
    (by intro eq; rw [eq] at B' ab; omega)
  rcases e with e|e|e|e <;> rw [e] at Z <;> omega
#print axioms noLarge

private theorem walk (C : Patch P r) (w : C.h-C.l+1 < r) (h : C.t-C.b+1 < r)
    {x y u v : Int} (m : C.mem (P.atCell x y))
    (hu : C.l ≤ u ∧ u ≤ C.h) (hv : C.b ≤ v ∧ v ≤ C.t) :
    C.mem (P.atCell u v) := by
  have := C.bound m
  have step {i j} (n : Near x y i j) (hi : C.l ≤ i ∧ i ≤ C.h)
      (hj : C.b ≤ j ∧ j ≤ C.t) :=
    C.closed m n (noLarge C w h hi hj)
  if e : x < u then
    exact walk C w h (step (i:=x+1) (j:=y) (by unfold Near; omega) (by omega) (by omega)) hu hv
  else if f : u < x then
    exact walk C w h (step (i:=x-1) (j:=y) (by unfold Near; omega) (by omega) (by omega)) hu hv
  else if g : y < v then
    exact walk C w h (step (i:=x) (j:=y+1) (by unfold Near; omega) (by omega) (by omega)) hu hv
  else if k : v < y then
    exact walk C w h (step (i:=x) (j:=y-1) (by unfold Near; omega) (by omega) (by omega)) hu hv
  else
    rwa [show u = x by omega, show v = y by omega]
termination_by (u-x).toNat + (x-u).toNat + (v-y).toNat + (y-v).toNat
decreasing_by all_goals omega

theorem rectangle (C : Patch P r) (w : C.h-C.l+1 < r) (h : C.t-C.b+1 < r)
    (x y : Int) :
    C.mem (P.atCell x y) ↔ C.l ≤ x ∧ x ≤ C.h ∧ C.b ≤ y ∧ y ≤ C.t := by
  obtain ⟨_,m⟩ := C.left
  exact ⟨fun z => C.bound z, fun z => walk C w h m ⟨z.1,z.2.1⟩ z.2.2⟩

/-- Finite chains only, with no bound on length. -/
inductive Reach (P : Plane) (r : Int) (seed : Tile) : Tile → Prop
  | start : seed.s < r → Reach P r seed seed
  | step {x y u v} : Reach P r seed (P.atCell x y) → Near x y u v →
      (P.atCell u v).s < r → Reach P r seed (P.atCell u v)

def budget : List Tile → Int
  | [] => 0
  | i :: is => i.s + budget is

/-- Total projection length to the left of the cut k, with multiplicity. -/
def mass (f : Tile → Int) (k : Int) : List Tile → Int
  | [] => 0
  | i :: is => min i.s (max 0 (k - f i)) + mass f k is

private theorem bounds (f : Tile → Int) (k : Int) (L : List Tile) :
    0 ≤ mass f k L ∧ mass f k L ≤ budget L := by
  induction L with
  | nil => simp [mass,budget]
  | cons i is ih =>
    have := i.pos
    simp only [mass,budget]
    omega

private theorem mono (f : Tile → Int) (k : Int) (L : List Tile) :
    mass f k L ≤ mass f (k+1) L := by
  induction L with
  | nil => simp [mass]
  | cons i is ih => simp only [mass]; omega

private theorem gain (f : Tile → Int) (k : Int) (L : List Tile) {i : Tile}
    (m : i ∈ L) (hit : f i ≤ k ∧ k < f i + i.s) :
    mass f k L + 1 ≤ mass f (k+1) L := by
  induction L with
  | nil => simp at m
  | cons j js ih =>
    simp only [mass]
    rcases List.mem_cons.mp m with e|e
    · subst j
      have := mono f k js
      omega
    · have := ih e
      omega
#print axioms rectangle

structure Axis where
  low : Tile → Int
  coord : Int → Int → Int
  hit : ∀ {i x y}, Holds i x y → low i ≤ coord x y ∧ coord x y < low i + i.s
  step : ∀ {x y u v}, Near x y u v →
    coord u v ≤ coord x y + 1 ∧ coord x y ≤ coord u v + 1

def X : Axis := ⟨Tile.x, fun x _ => x, fun a => ⟨a.1,a.2.1⟩,
  fun n => by unfold Near at n; omega⟩
def Y : Axis := ⟨Tile.y, fun _ y => y, fun a => a.2.2,
  fun n => by unfold Near at n; omega⟩

variable {seed : Tile} {L : List Tile}

theorem small {i : Tile} (a : Reach P r seed i) : i.s < r := by
  cases a with
  | start h => exact h
  | step _ _ h => exact h

private theorem span (A : Axis) (inv : ∀ i, Reach P r seed i → i ∈ L)
    {x y u v} (a : Reach P r seed (P.atCell x y)) (b : Reach P r seed (P.atCell u v)) :
    A.coord u v - A.coord x y + 1 ≤ budget L := by
  have cover (k : Int) (lo : A.coord x y ≤ k) (hi : k ≤ A.coord u v) :
      ∃ i ∈ L, A.low i ≤ k ∧ k < A.low i + i.s := by
    apply Classical.byContradiction
    intro miss
    have side {i} (m : Reach P r seed i) : A.low i + i.s ≤ k ∨ k < A.low i := by
      have no : ¬ (A.low i ≤ k ∧ k < A.low i + i.s) := fun z => miss ⟨i,inv i m,z⟩
      omega
    have same {i} (m : Reach P r seed i) : A.low i ≤ k ↔ A.low seed ≤ k := by
      induction m with
      | start _ => exact Iff.rfl
      | @step p q s t prev n lt ih =>
        have left := side prev
        have right := side (.step prev n lt)
        have h₁ := A.hit (P.covers p q)
        have h₂ := A.hit (P.covers s t)
        have h₃ := A.step n
        omega
    have h₁ := A.hit (P.covers x y)
    have h₂ := A.hit (P.covers u v)
    have h₃ := same a
    have h₄ := same b
    have h₅ := side b
    omega
  let rec sum (k : Int) (h : k ≤ A.coord u v + 1) :
      k - A.coord x y ≤ mass A.low k L := by
    if e : k ≤ A.coord x y then
      have := bounds A.low k L
      omega
    else
      obtain ⟨i,m,z⟩ := cover (k-1) (by omega) (by omega)
      have g := gain A.low (k-1) L m z
      rw [show k-1+1 = k by omega] at g
      have prev := sum (k-1) (by omega)
      omega
  termination_by (k - A.coord x y).toNat
  decreasing_by omega
  have := sum (A.coord u v + 1) (by omega)
  have := bounds A.low (A.coord u v + 1) L
  omega

private theorem extreme (Q : Int → Prop) (B : Int) (bd : ∀ i, Q i → i ≤ B)
    (k : Int) (a : Q k) : ∃ j, Q j ∧ ∀ i, Q i → i ≤ j := by
  by_cases e : ∃ i, Q i ∧ k < i
  · obtain ⟨i,m,h⟩ := e
    exact extreme Q B bd i m
  · exact ⟨k,a,fun i m => Int.le_of_not_gt (fun z => e ⟨i,m,z⟩)⟩
termination_by (B-k).toNat
decreasing_by have := bd i m; omega

private theorem ends (A : Axis) (inv : ∀ i, Reach P r seed i → i ∈ L)
    {x y} (a : Reach P r seed (P.atCell x y)) :
    ∃ l h, (∃ i j, Reach P r seed (P.atCell i j) ∧ A.coord i j = l) ∧
      (∃ i j, Reach P r seed (P.atCell i j) ∧ A.coord i j = h) ∧
      (∀ i j, Reach P r seed (P.atCell i j) → l ≤ A.coord i j ∧ A.coord i j ≤ h) ∧
      h-l+1 ≤ budget L := by
  obtain ⟨h,⟨u,v,b,rfl⟩,high⟩ := extreme
    (fun z => ∃ i j, Reach P r seed (P.atCell i j) ∧ A.coord i j = z)
    (A.coord x y + budget L) (by
      rintro _ ⟨i,j,m,rfl⟩
      have := span A inv a m
      omega) _ ⟨x,y,a,rfl⟩
  obtain ⟨l,⟨s,t,c,rfl⟩,low⟩ := extreme
    (fun z => ∃ i j, Reach P r seed (P.atCell i j) ∧ -A.coord i j = z)
    (budget L - A.coord x y) (by
      rintro _ ⟨i,j,m,rfl⟩
      have := span A inv m a
      omega) _ ⟨x,y,a,rfl⟩
  refine ⟨_,_,⟨s,t,c,rfl⟩,⟨u,v,b,rfl⟩,?_,span A inv c b⟩
  intro i j m
  have := low _ ⟨i,j,m,rfl⟩
  exact ⟨by omega,high _ ⟨i,j,m,rfl⟩⟩

/-- Only the reachable part needs a finite inventory. -/
theorem gap (P : Plane) (r : Int) (x y : Int) (a : (P.atCell x y).s < r)
    (L : List Tile) (inv : ∀ i, Reach P r (P.atCell x y) i → i ∈ L)
    (strict : budget L < r) :
    ∃ l h b t : Int, l ≤ x ∧ x ≤ h ∧ b ≤ y ∧ y ≤ t ∧
      h-l+1 ≤ budget L ∧ t-b+1 ≤ budget L ∧
      ∀ u v, Reach P r (P.atCell x y) (P.atCell u v) ↔
        l ≤ u ∧ u ≤ h ∧ b ≤ v ∧ v ≤ t := by
  have start : Reach P r (P.atCell x y) (P.atCell x y) := .start a
  obtain ⟨l,h,⟨i,j,m,e⟩,⟨k,n,q,f⟩,bx,w⟩ := ends X inv start
  obtain ⟨b,t,⟨s,z,c,g⟩,⟨p,o,d,u⟩,by',ht⟩ := ends Y inv start
  simp only [X,Y] at e f g u bx by'
  subst l h b t
  let C : Patch P r := ⟨Reach P r (P.atCell x y),fun m n z => .step m n z,
    i,z,k,o,fun {a b} m => ⟨(bx a b m).1,(bx a b m).2,by' a b m⟩,
    ⟨j,m⟩,⟨n,q⟩,⟨s,c⟩,⟨p,d⟩⟩
  exact ⟨i,k,z,o,(bx x y start).1,(bx x y start).2,(by' x y start).1,
    (by' x y start).2,w,ht,rectangle C (Int.lt_of_le_of_lt w strict)
      (Int.lt_of_le_of_lt ht strict)⟩

#print axioms gap

def Distinct (P : Plane) : Prop :=
  ∀ x y u v, (P.atCell x y).s = (P.atCell u v).s → P.atCell x y = P.atCell u v

def Cut (P : Plane) (r : Int) : Prop :=
  ∃ S : List Int, (∀ s ∈ S, 0 < s) ∧ S.sum < r ∧
    ∀ x y, (P.atCell x y).s < r → (P.atCell x y).s ∈ S

private theorem realize (dist : Distinct P) (S : List Int) (pos : ∀ s ∈ S, 0 < s) :
    ∃ L, budget L ≤ S.sum ∧ ∀ x y, (P.atCell x y).s ∈ S → P.atCell x y ∈ L := by
  induction S with
  | nil => exact ⟨[],by simp [budget],by simp⟩
  | cons s S ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp pos
    obtain ⟨L,h,m⟩ := ih q
    rw [List.sum_cons]
    by_cases e : ∃ x y, (P.atCell x y).s = s
    · obtain ⟨x,y,a⟩ := e
      refine ⟨P.atCell x y :: L,by rw [budget,a]; omega,?_⟩
      intro i j z
      exact List.mem_cons.mpr ((List.mem_cons.mp z).imp
        (fun b => dist i j x y (b.trans a.symm)) (m i j))
    · refine ⟨L,by omega,?_⟩
      intro i j z
      exact m i j ((List.mem_cons.mp z).resolve_left (fun b => e ⟨i,j,b⟩))

theorem sideGap (dist : Distinct P) (cut : Cut P r) (x y : Int)
    (a : (P.atCell x y).s < r) :
    ∃ l h b t : Int, h-l+1 < r ∧ t-b+1 < r ∧
      ∀ u v, Reach P r (P.atCell x y) (P.atCell u v) ↔
        l ≤ u ∧ u ≤ h ∧ b ≤ v ∧ v ≤ t := by
  obtain ⟨S,pos,lt,all⟩ := cut
  obtain ⟨L,bd,m⟩ := realize dist S pos
  have inv : ∀ i, Reach P r (P.atCell x y) i → i ∈ L := by
    intro i z
    cases z with
    | start e => exact m x y (all x y e)
    | step _ _ e => exact m _ _ (all _ _ e)
  obtain ⟨l,h,b,t,_,_,_,_,w,d,z⟩ := gap P r x y a L inv (by omega)
  exact ⟨l,h,b,t,by omega,by omega,z⟩

/-- A fixed destination needs only finitely many intermediate sides. -/
theorem eventuallyReach (P : Plane) (x y u v : Int) :
    ∃ N : Int, ∀ r > N, Reach P r (P.atCell x y) (P.atCell u v) := by
  have via {i j} (n : Near i j u v)
      (z : ∃ N : Int, ∀ r > N, Reach P r (P.atCell x y) (P.atCell i j)) :
      ∃ N : Int, ∀ r > N, Reach P r (P.atCell x y) (P.atCell u v) := by
    obtain ⟨N,e⟩ := z
    exact ⟨max N (P.atCell u v).s,fun r h => .step (e r (by omega)) n (by omega)⟩
  if e : x < u then
    exact via (by unfold Near; omega) (eventuallyReach P x y (u-1) v)
  else if f : u < x then
    exact via (by unfold Near; omega) (eventuallyReach P x y (u+1) v)
  else if g : y < v then
    exact via (by unfold Near; omega) (eventuallyReach P x y u (v-1))
  else if k : v < y then
    exact via (by unfold Near; omega) (eventuallyReach P x y u (v+1))
  else
    rw [show u = x by omega, show v = y by omega]
    exact ⟨_,fun _ a => .start a⟩
termination_by (u-x).toNat + (x-u).toNat + (v-y).toNat + (y-v).toNat
decreasing_by all_goals omega

theorem nested {i j : Tile} {s : Int} (z : Reach P r i j) (h : r ≤ s) :
    Reach P s i j := by
  induction z with
  | start a => exact .start (by omega)
  | step _ n a ih => exact .step ih n (by omega)

/-- For each fixed window, every sufficiently large gap works simultaneously
for the whole window. No uniform threshold over the plane is asserted. -/
theorem exhaustion (dist : Distinct P) (cofinal : ∀ N : Int, ∃ r > N, Cut P r)
    (x y a b c d : Int) :
    ∃ R : Int, Cut P R ∧ ∀ r ≥ R, Cut P r →
      ∃ l h f t : Int, h-l+1 < r ∧ t-f+1 < r ∧
        l ≤ a ∧ b ≤ h ∧ f ≤ c ∧ d ≤ t ∧
        ∀ u v, Reach P r (P.atCell x y) (P.atCell u v) ↔
          l ≤ u ∧ u ≤ h ∧ f ≤ v ∧ v ≤ t := by
  obtain ⟨M,p⟩ := eventuallyReach P x y a c
  obtain ⟨N,q⟩ := eventuallyReach P x y b d
  obtain ⟨R,e,k⟩ := cofinal (max (P.atCell x y).s (max M N))
  refine ⟨R,k,?_⟩
  intro r hr cut
  obtain ⟨l,h,f,t,w,z,iff⟩ := sideGap dist cut x y (by omega)
  have := (iff a c).mp (p r (by omega))
  have := (iff b d).mp (q r (by omega))
  exact ⟨l,h,f,t,w,z,by omega,by omega,by omega,by omega,iff⟩

#print axioms sideGap
#print axioms eventuallyReach
#print axioms nested
#print axioms exhaustion
end Tiler28
