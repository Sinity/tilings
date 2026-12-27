module

public import Check.MoreTilings
public import Mathlib.Tactic

@[expose] public section

/-!
# Three odd squares and every even square

`Triple.plane`: for odd `a < b < c` the squares of sides `a, b, c, 2, 4, 6, ...`, one of each, tile
the plane. The three odd squares are placed first. Around them stay two quadrants and two regions
from which a corner is missing; two sequences of even squares turn these into quadrants (`grow`), and
the other even squares fill the quadrants (`fill`, from `MoreTilingsCheck.theorem_M_finitely_many`).
-/

namespace Triple
open Finset Filter
set_option maxHeartbeats 1000000

def s (w h : ℕ) : ℕ → ℕ
  | 0 => w
  | i+1 => s (w+h) w i

variable {w h W H : ℕ}

lemma monoS (hw : 0<w) (hh : 0<h) : StrictMono (s w h) := by
  apply strictMono_nat_of_lt_succ
  intro i
  induction i generalizing w h with
  | zero => simp [s,hh]
  | succ i ih => exact ih (by omega : 0<w+h) hw

def Apart (w h W H : ℕ) := ∀ i j, s w h i ≠ s W H j

lemma dropL (p : 0<W) (q : 0<H) (lt : w<W)
    (tail : Apart (w+h) w W H) : Apart w h W H := by
  rintro (_|i) j
  · exact ne_of_lt (lt.trans_le ((monoS p q).monotone (Nat.zero_le j)))
  exact tail i j

lemma dropR (p : 0<w) (q : 0<h) (lt : W<w)
    (tail : Apart w h (W+H) W) : Apart w h W H := by
  rintro i (_|j)
  · exact ne_of_gt (lt.trans_le ((monoS p q).monotone (Nat.zero_le i)))
  exact tail i j

lemma advance (a : w<W) (b : w+h<W+H) (i : ℕ) : s w h i < s W H i := by
  induction i generalizing w h W H with
  | zero => exact a
  | succ i ih => exact ih b (by omega)

lemma alt (p : 0<w) (q : 0<h) (a : w<W) (b : W<w+h)
    (c : w+h<W+H) (d : W+H<w+h+w) : Apart w h W H := by
  intro i j
  by_cases e : i ≤ j
  · exact ne_of_lt (((monoS p q).monotone e).trans_lt (advance a c j))
  exact ne_of_gt ((advance b d j).trans_le ((monoS p q).monotone (show j+1 ≤ i by omega)))

theorem table (a b c : ℕ) (pa : 0<a) (ab : a<b) (bc : b<c) (ob : b%2=1) :
    Apart (c+a) (c-b) (c+b) (c-a) ∨ Apart (c+a) (c-b) (c-a) (c+b) ∨
    Apart (c-b) (c+a) (c-a) (c+b) := by
  rcases lt_trichotomy (c+3*a) (2*b) with l|l|l
  · left
    apply dropL (by omega) (by omega) (by omega)
    apply alt <;> omega
  · right; right
    apply dropL (by omega) (by omega) (by omega)
    apply dropR (by omega) (by omega) (by omega)
    apply dropL (by omega) (by omega) (by omega)
    apply alt <;> omega
  by_cases t : 2*a < b
  · right; left
    apply dropR (by omega) (by omega) (by omega)
    apply dropL (by omega) (by omega) (by omega)
    apply alt <;> omega
  rcases lt_trichotomy (c+a) (2*b) with e|e|e
  · left
    apply dropL (by omega) (by omega) (by omega)
    apply dropL (by omega) (by omega) (by omega)
    apply dropR (by omega) (by omega) (by omega)
    apply dropR (by omega) (by omega) (by omega)
    apply alt <;> omega
  · right; right
    apply dropL (by omega) (by omega) (by omega)
    apply dropR (by omega) (by omega) (by omega)
    apply dropL (by omega) (by omega) (by omega)
    apply dropL (by omega) (by omega) (by omega)
    apply dropR (by omega) (by omega) (by omega)
    apply dropR (by omega) (by omega) (by omega)
    apply alt <;> omega
  left
  apply alt <;> omega


abbrev Pt := ℤ × ℤ
abbrev Region := ℤ → ℤ → Prop
def hit (p : Pt) (n : ℕ) (u v : ℤ) :=
  p.1 ≤ u ∧ u < p.1+n ∧ p.2 ≤ v ∧ v < p.2+n
def Tiles (R : Region) (A : Set ℕ) :=
  ∃ p : ℕ → Pt, (∀ u v, R u v → ∃! n, n ∈ A ∧ hit (p n) n u v) ∧
    ∀ n ∈ A, ∀ u v, hit (p n) n u v → R u v

def corner (w h : ℕ) (u v : ℤ) :=
  0 ≤ u ∧ 0 ≤ v ∧ (w ≤ u ∨ h ≤ v)

def pos (w h : ℕ) : ℕ → Pt
  | 0 => (0,h)
  | i+1 => (pos (w+h) w i).swap

lemma tailHit (i : ℕ) (u v : ℤ) :
    hit (pos w h (i+1)) (s w h (i+1)) u v ↔ hit (pos (w+h) w i) (s (w+h) w i) v u := by
  simp only [hit, pos, s, Prod.fst_swap, Prod.snd_swap]
  tauto

lemma inside (i : ℕ) (u v : ℤ) :
    hit (pos w h i) (s w h i) u v → corner w h u v := by
  induction i generalizing w h u v with
  | zero => simp only [pos,s,hit,corner]; omega
  | succ i ih =>
    rw [tailHit]
    intro he
    have := ih _ _ he
    unfold corner at *
    omega

lemma uniq (i j : ℕ) (u v : ℤ) :
    hit (pos w h i) (s w h i) u v → hit (pos w h j) (s w h j) u v → i=j := by
  induction i generalizing w h u v j with
  | zero =>
    rintro e f
    cases j with
    | zero => rfl
    | succ j =>
      have g := inside _ _ _ ((tailHit _ _ _).mp f)
      simp only [pos,s,hit,corner] at e g
      omega
  | succ i ih =>
    intro e f
    cases j with
    | zero =>
      have g := inside _ _ _ ((tailHit _ _ _).mp e)
      simp only [pos,s,hit,corner] at f g
      omega
    | succ j => exact congrArg Nat.succ (ih j v u ((tailHit _ _ _).mp e) ((tailHit _ _ _).mp f))

lemma cover (hw : 0<w) (hh : 0<h) (u v : ℤ) (e : corner w h u v) :
    ∃ i, hit (pos w h i) (s w h i) u v := by
  suffices ∀ k : ℕ, u < (w:ℤ)+k → v < (h:ℤ)+k → ∃ i, hit (pos w h i) (s w h i) u v from
    this (u.toNat+v.toNat+1) (by omega) (by omega)
  intro k
  induction k generalizing w h with
  | zero => unfold corner at e; omega
  | succ k ih =>
    intro hu hv
    by_cases f : hit (pos w h 0) (s w h 0) u v
    · exact ⟨0,f⟩
    by_cases g : hit (pos (w+h) w 0) (s (w+h) w 0) v u
    · exact ⟨1,(tailHit 0 u v).mpr g⟩
    simp only [pos,s,hit,corner] at e f g
    obtain ⟨i,hi⟩ := ih (by omega : 0<w+h+w) (by omega : 0<w+h)
      (by unfold corner; omega) (by omega) (by omega)
    exact ⟨i+2,(tailHit _ _ _).mpr ((tailHit _ _ _).mpr hi)⟩

lemma grow (hw : 0<w) (hh : 0<h) : Tiles (corner w h) (Set.range (s w h)) := by
  let inv := Function.invFun (s w h)
  have left : Function.LeftInverse inv (s w h) := Function.leftInverse_invFun (monoS hw hh).injective
  refine ⟨fun n => pos w h (inv n), ?_, ?_⟩
  · intro u v e
    obtain ⟨i,hi⟩ := cover hw hh u v e
    refine ⟨s w h i, ⟨⟨i,rfl⟩, by simp only [left i]; exact hi⟩, ?_⟩
    rintro _ ⟨⟨j,rfl⟩,hj⟩
    simp only [left j] at hj
    rw [uniq j i u v hj hi]
  rintro _ ⟨i,rfl⟩ u v
  simp only [left i]
  exact inside i u v


lemma dbl (hw : 0<w) (hh : 0<h) (i : ℕ) : 2^(i/2) ≤ s w h i := by
  induction i using Nat.twoStepInduction generalizing w h with
  | zero => simp [s]; omega
  | one => simp [s]; omega
  | more i ih ih2 =>
    rw [show (i+2)/2 = i/2+1 by omega, pow_succ]
    have eq : s w h (i+2) = s w h (i+1) + s w h i := by
      clear ih ih2
      induction i generalizing w h with
      | zero => rfl
      | succ i e => exact e (by omega : 0<w+h) hw
    rw [eq]
    have : s w h i < s w h (i+1) := monoS hw hh (Nat.lt_succ_self i)
    specialize ih hw hh
    omega

def both (w h W H : ℕ) := Set.range (s w h) ∪ Set.range (s W H)
open scoped ENat
noncomputable def demand (A : Set ℕ) (n : ℕ) : ℕ∞ := by
  classical
  exact if 2*n ∈ A then 0 else 1

lemma sparse (p : 0<w) (q : 0<h) (r : 0<W) (t : 0<H) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, (((Icc 1 N).filter (fun n => demand (both w h W H) n = 0)).card : ℝ)
      ≤ N / Real.log N ^ 14 := by
  apply eventually_atTop.1
  filter_upwards [StrongFilling.eventually_log_pow 32 15 one_pos,
    eventually_ge_atTop (4 : ℕ)] with N big hN
  rw [Real.rpow_one] at big
  let j := Nat.log 2 (2*N)
  let m := 2*(j+1)
  have bound (a b : ℕ) (ha : 0<a) (hb : 0<b) (n : ℕ) (hn : n ≤ N)
      (e : 2*n ∈ Set.range (s a b)) : n ∈ (range m).image (fun i => s a b i / 2) := by
    obtain ⟨i,hi⟩ := e
    have d := dbl ha hb i
    have l : i/2 ≤ j := Nat.le_log_of_pow_le (by decide : 1<2) (by omega)
    exact mem_image.mpr ⟨i,mem_range.mpr (by unfold m; omega),by omega⟩
  have sub : (Icc 1 N).filter (fun n => demand (both w h W H) n = 0) ⊆
      (range m).image (fun i => s w h i / 2) ∪ (range m).image (fun i => s W H i / 2) := by
    intro n hn
    obtain ⟨hn,e⟩ := mem_filter.mp hn
    have ne := (mem_Icc.mp hn).2
    have e : 2*n ∈ both w h W H := by
      by_contra hn
      simp [demand,hn] at e
    change 2*n ∈ Set.range (s w h) ∨ 2*n ∈ Set.range (s W H) at e
    exact mem_union.mpr (e.imp (bound w h p q n ne) (bound W H r t n ne))
  have card := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_range] at card
  have lj : (j:ℝ) * Real.log 2 ≤ Real.log 2 + Real.log N := by
    have d : 2^j ≤ 2*N := Nat.pow_log_le_self _ (by omega)
    have dd : (2:ℝ)^j ≤ 2*N := by exact_mod_cast d
    have E := Real.log_le_log (by positivity) dd
    rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at E
  have ln : 1 ≤ Real.log N := by
    have e := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ N by exact_mod_cast hN)
    rw [Real.log_pow] at e
    norm_num at e
    linarith [Real.log_two_gt_d9]
  have est : (↑(m+m) : ℝ) ≤ 32 * Real.log N := by
    unfold m
    push_cast
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) j]
  refine le_trans (by exact_mod_cast card : _ ≤ (↑(m+m) : ℝ)) (est.trans ?_)
  rw [le_div_iff₀ (by positivity : 0 < Real.log N ^ 14)]
  convert big using 1
  ring

variable {R T : Region} {A B : Set ℕ}

lemma glue (l : Tiles R A) (r : Tiles T B)
    (sep : ∀ n ∈ A, n ∉ B) (space : ∀ u v, R u v → ¬T u v) :
    Tiles (fun u v => R u v ∨ T u v) (A ∪ B) := by
  classical
  obtain ⟨p,hp,ip⟩ := l
  obtain ⟨q,hq,iq⟩ := r
  let f := fun n => if n ∈ A then p n else q n
  have e (n) (hn : n ∈ A) : f n = p n := ite_eq_left hn
  have g (n) (hn : n ∈ B) : f n = q n := ite_eq_right (fun h => sep _ h hn)
  refine ⟨f,?_,?_⟩
  · intro u v huv
    rcases huv with ha|hb
    · obtain ⟨n,⟨hn,en⟩,un⟩ := hp u v ha
      refine ⟨n,⟨Or.inl hn,by rwa [e n hn]⟩,?_⟩
      rintro m ⟨hm,em⟩
      rcases hm with hm|hm
      · exact un m ⟨hm,by rwa [e m hm] at em⟩
      exact False.elim (space u v ha (iq m hm u v (by rwa [g m hm] at em)))
    obtain ⟨n,⟨hn,en⟩,un⟩ := hq u v hb
    refine ⟨n,⟨Or.inr hn,by rwa [g n hn]⟩,?_⟩
    rintro m ⟨hm,em⟩
    rcases hm with hm|hm
    · exact False.elim (space u v (ip m hm u v (by rwa [e m hm] at em)) hb)
    exact un m ⟨hm,by rwa [g m hm] at em⟩
  rintro n (hn|hn) u v en
  · exact Or.inl (ip n hn u v (by rwa [e n hn] at en))
  exact Or.inr (iq n hn u v (by rwa [g n hn] at en))

lemma move (l : Tiles R A) (U V : ℤ → ℤ → ℤ) (f : Pt → ℕ → Pt)
    (e : ∀ p n u v, hit (f p n) n u v ↔ hit p n (U u v) (V u v)) :
    Tiles (fun u v => R (U u v) (V u v)) A := by
  obtain ⟨p,hp,ip⟩ := l
  refine ⟨fun n => f (p n) n,?_,?_⟩
  · intro u v h
    simpa only [e] using hp _ _ h
  exact fun n hn u v h => ip n hn _ _ ((e _ _ _ _).mp h)

lemma flipGrow (p : 0<w) (q : 0<h) :
    Tiles (corner w h) (Set.range (s h w)) := by
  have e := move (grow q p) (fun _ v => v) (fun u _ => u) (fun z _ => z.swap)
    (by intros; simp only [hit,Prod.fst_swap,Prod.snd_swap]; tauto)
  convert e using 1
  funext u v
  apply propext
  unfold corner
  tauto

lemma single (p : Pt) (n : ℕ) : Tiles (hit p n) {n} := by
  refine ⟨fun _ => p,fun u v e => ⟨n,⟨rfl,e⟩,fun _ h => h.1⟩,?_⟩
  rintro m (rfl : m = n) u v h
  exact h

def evens : Set ℕ := {n | 0<n ∧ n%2=0}
def quad (u v : ℤ) := 0 ≤ u ∧ 0 ≤ v

lemma fill (p : 0<w) (q : 0<h) (r : 0<W) (t : 0<H) :
    ∃ L J : Set ℕ, Tiles quad L ∧ Tiles quad J ∧ (∀ n ∈ L, n ∉ J) ∧
      L ∪ J = evens \ both w h W H := by
  let A := both w h W H
  obtain ⟨k,x,y,all⟩ := MoreTilingsCheck.theorem_M_finitely_many 2 (by decide)
    (demand A) (sparse p q r t)
  have ok (n i : ℕ) : (i : ℕ∞) < demand A n ↔ 2*n ∉ A ∧ i=0 := by
    by_cases hn : 2*n ∈ A
    · simp [demand,hn]
    simp [demand,hn]
  let S := fun d : Fin 2 => {m : ℕ | m ∈ evens \ A ∧ k (m/2,0) = d}
  let f := fun m : ℕ => ((2:ℤ)*x (m/2,0),(2:ℤ)*y (m/2,0))
  have tile (d : Fin 2) : Tiles quad (S d) := by
    refine ⟨f,?_,?_⟩
    · intro u v huv
      unfold quad at huv
      obtain ⟨⟨n,i⟩,⟨⟨hn,hi⟩,hd,hxy⟩,un⟩ := all d (u.toNat/2) (v.toNat/2)
      obtain ⟨na,rfl⟩ := (ok n i).mp hi
      have eq : 2*n/2=n := by omega
      change 1 ≤ n at hn
      simp only at hxy
      refine ⟨2*n,⟨⟨⟨⟨by omega,by omega⟩,na⟩,by rw [eq]; exact hd⟩,?_⟩,?_⟩
      · simp only [f,hit,eq]; omega
      rintro m ⟨⟨⟨⟨hm,he⟩,ma⟩,md⟩,ef⟩
      simp only [f,hit] at ef
      have me : 2*(m/2)=m := by omega
      have e : (m/2,0) = (n,0) :=
        un (m/2,0) ⟨⟨by simp only; omega,(ok _ _).mpr ⟨by rwa [me],rfl⟩⟩,md,by simp only; omega⟩
      have := congrArg Prod.fst e
      simp only at this
      omega
    intro m _ u v e
    simp only [f,hit] at e
    unfold quad
    omega
  refine ⟨S 0,S 1,tile 0,tile 1,?_,?_⟩
  · intro n hn hm
    exact (by decide : (0:Fin 2) ≠ 1) (hn.2.symm.trans hm.2)
  ext n
  constructor
  · rintro (e|e) <;> exact e.1
  intro e
  have two : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
  exact (two (k (n/2,0))).imp (fun h => ⟨e,h⟩) (fun h => ⟨e,h⟩)


def free (a b c : ℕ) (u v : ℤ) :=
  (u < -(a:ℤ) ∧ (c:ℤ)-a ≤ v) ∨ ((c:ℤ)+b ≤ u ∧ v < b)

lemma ordinary (a b c : ℕ) (p : 0<w) (q : 0<h) (r : 0<W) (t : 0<H) :
    Tiles (free a b c) (evens \ both w h W H) := by
  obtain ⟨L,J,l,j,dis,eq⟩ := fill p q r t
  have left := move l (fun u _ => -(a:ℤ)-1-u) (fun _ v => v-c+a)
    (fun z n => (-(a:ℤ)-z.1-n,z.2+c-a)) (by intros; simp only [hit]; omega)
  have right := move j (fun u _ => u-c-b) (fun _ v => (b:ℤ)-1-v)
    (fun z n => (z.1+c+b,(b:ℤ)-z.2-n)) (by intros; simp only [hit]; omega)
  rw [← eq]
  convert glue left right dis (by intros; unfold quad at *; omega) using 1
  funext u v
  apply propext
  unfold free quad
  omega

def cut (a b c : ℕ) (u v : ℤ) :=
  corner (c+a) (c-b) (u+a) (v-b) ∨
  corner (c+b) (c-a) ((c:ℤ)+b-1-u) ((c:ℤ)-a-1-v)

def core (a b c : ℕ) (u v : ℤ) :=
  (hit (-(a:ℤ),(c:ℤ)-a) a u v ∨ hit (c,0) b u v) ∨ hit (0,0) c u v

lemma partition (a b c : ℕ) (ab : a<b) (bc : b<c) (u v : ℤ) :
    (cut a b c u v ∨ free a b c u v ∨ core a b c u v) ∧
    (cut a b c u v → ¬free a b c u v) ∧
    (core a b c u v → ¬(cut a b c u v ∨ free a b c u v)) := by
  simp only [core,hit,cut,corner,free]
  omega

lemma seed (a b c : ℕ) (ab : a<b) (bc : b<c) :
    Tiles (core a b c) (({a} ∪ {b} : Set ℕ) ∪ {c}) := by
  have l := glue (single (-(a:ℤ),(c:ℤ)-a) a) (single (c,0) b)
    (by simp; omega) (by intros; simp only [hit] at *; omega)
  exact glue l (single (0,0) c) (by simp; omega) (by intros; simp only [hit] at *; omega)

lemma evenS (p : 0<w) (q : 0<h) (e : w%2=0) (f : h%2=0) :
    Set.range (s w h) ⊆ evens := by
  rintro _ ⟨i,rfl⟩
  induction i generalizing w h with
  | zero => exact ⟨p,e⟩
  | succ i ih => exact ih (by omega : 0<w+h) p (by omega) e

lemma assemble (a b c : ℕ) (ab : a<b) (bc : b<c)
    (p : 0<w) (q : 0<h) (r : 0<W) (t : 0<H)
    (e : w%2=0) (f : h%2=0) (g : W%2=0) (i : H%2=0)
    (dis : Apart w h W H)
    (X : Tiles (corner (c+a) (c-b)) (Set.range (s w h)))
    (Y : Tiles (corner (c+b) (c-a)) (Set.range (s W H))) :
    Tiles (fun u v => cut a b c u v ∨ free a b c u v) evens := by
  have l := move X (fun u _ => u+a) (fun _ v => v-b)
    (fun z _ => (z.1-a,z.2+b)) (by intros; simp only [hit]; omega)
  have j := move Y (fun u _ => (c:ℤ)+b-1-u) (fun _ v => (c:ℤ)-a-1-v)
    (fun z n => ((c:ℤ)+b-z.1-n,(c:ℤ)-a-z.2-n)) (by intros; simp only [hit]; omega)
  have tile : Tiles (cut a b c) (both w h W H) := by
    refine glue l j ?_ ?_
    · rintro _ ⟨k,rfl⟩ ⟨m,hm⟩
      exact dis k m hm.symm
    intros
    unfold corner at *
    omega
  have sub : both w h W H ⊆ evens := Set.union_subset (evenS p q e f) (evenS r t g i)
  have eq : both w h W H ∪ (evens \ both w h W H) = evens := by
    ext n
    exact ⟨fun z => z.elim (@sub n) And.left,
      fun z => or_iff_not_imp_left.mpr fun hn => ⟨z,hn⟩⟩
  rw [← eq]
  exact glue tile (ordinary a b c p q r t) (fun _ hn h' => h'.2 hn)
    (fun u v => (partition a b c ab bc u v).2.1)

def sides (a b c : ℕ) : Set ℕ := (({a} ∪ {b}) ∪ {c}) ∪ evens

theorem triple (a b c : ℕ) (ab : a<b) (bc : b<c)
    (oa : a%2=1) (ob : b%2=1) (oc : c%2=1) :
    Tiles (fun _ _ => True) (sides a b c) := by
  have x : 0<c+a := by omega
  have y : 0<c-b := by omega
  have z : 0<c+b := by omega
  have t : 0<c-a := by omega
  have rest : Tiles (fun u v => cut a b c u v ∨ free a b c u v) evens := by
    rcases table a b c (by omega) ab bc ob with d|d|d
    · exact assemble a b c ab bc x y z t (by omega) (by omega) (by omega) (by omega)
        d (grow x y) (grow z t)
    · exact assemble a b c ab bc x y t z (by omega) (by omega) (by omega) (by omega)
        d (grow x y) (flipGrow z t)
    exact assemble a b c ab bc y x t z (by omega) (by omega) (by omega) (by omega)
      d (flipGrow x y) (flipGrow z t)
  have sep : ∀ n ∈ (({a} ∪ {b} : Set ℕ) ∪ {c}), n ∉ evens := by
    simp only [Set.mem_union,Set.mem_singleton_iff,evens,Set.mem_ofPred_eq]
    intros; omega
  convert glue (seed a b c ab bc) rest sep
    (fun u v => (partition a b c ab bc u v).2.2) using 1
  funext u v
  apply propext
  have := (partition a b c ab bc u v).1
  tauto


  rfl

def half (p : Pt) (n : ℕ) (x y : ℝ) :=
  p.1 ≤ x ∧ x < (p.1:ℝ)+n ∧ p.2 ≤ y ∧ y < (p.2:ℝ)+n
def closedSq (p : Pt) (n : ℕ) (x y : ℝ) :=
  p.1 ≤ x ∧ x ≤ (p.1:ℝ)+n ∧ p.2 ≤ y ∧ y ≤ (p.2:ℝ)+n
def innerSq (p : Pt) (n : ℕ) (x y : ℝ) :=
  (p.1:ℝ) < x ∧ x < (p.1:ℝ)+n ∧ (p.2:ℝ) < y ∧ y < (p.2:ℝ)+n

lemma floors (p : Pt) (n : ℕ) (x y : ℝ) :
    hit p n ⌊x⌋ ⌊y⌋ ↔ half p n x y := by
  simp only [hit,Int.le_floor,Int.floor_lt,Int.cast_add,Int.cast_natCast,half]

lemma finiteBox (f : ℕ → Pt) (posA : ∀ n ∈ A, 0<n)
    (all : ∀ u v, ∃! n, n ∈ A ∧ hit (f n) n u v) (B : ℕ) :
    {n ∈ A | ∃ x y : ℝ, -(B:ℝ) ≤ x ∧ x ≤ B ∧ -(B:ℝ) ≤ y ∧ y ≤ B ∧
      closedSq (f n) n x y}.Finite := by
  choose label good using (fun u v => (all u v).exists)
  let I := Set.Icc (-(B:ℤ)-1) (B:ℤ)
  refine ((Set.finite_Icc (-(B:ℤ)-1) (B:ℤ)).prod (Set.finite_Icc (-(B:ℤ)-1) (B:ℤ))
    |>.image (fun z => label z.1 z.2)).subset ?_
  rintro n ⟨hn,x,y,lx,ux,ly,uy,px,qx,py,qy⟩
  have a : (f n).1 ≤ (B:ℤ) := by exact_mod_cast px.trans ux
  have b : (f n).2 ≤ (B:ℤ) := by exact_mod_cast py.trans uy
  have c : -(B:ℤ) ≤ (f n).1+n := by exact_mod_cast lx.trans qx
  have d : -(B:ℤ) ≤ (f n).2+n := by exact_mod_cast ly.trans qy
  have p := posA _ hn
  let u := max (-(B:ℤ)-1) (f n).1
  let v := max (-(B:ℤ)-1) (f n).2
  refine ⟨(u,v),⟨?_,?_⟩,(all u v).unique (good u v) ⟨hn,?_⟩⟩
  · change u ∈ I
    simp only [I,u,Set.mem_Icc]; omega
  · change v ∈ I
    simp only [I,v,Set.mem_Icc]; omega
  unfold hit u v
  omega

theorem plane (a b c : ℕ) (ab : a<b) (bc : b<c)
    (oa : a%2=1) (ob : b%2=1) (oc : c%2=1) :
    ∃ f : ℕ → ℤ × ℤ,
      (∀ x y : ℝ, ∃! n, n ∈ sides a b c ∧ half (f n) n x y) ∧
      (∀ x y : ℝ, ∃ n ∈ sides a b c, closedSq (f n) n x y) ∧
      (∀ x y : ℝ, ∀ n ∈ sides a b c, ∀ m ∈ sides a b c,
        innerSq (f n) n x y → innerSq (f m) m x y → n=m) ∧
      ∀ B : ℕ, {n ∈ sides a b c | ∃ x y : ℝ, -(B:ℝ) ≤ x ∧ x ≤ B ∧
        -(B:ℝ) ≤ y ∧ y ≤ B ∧ closedSq (f n) n x y}.Finite := by
  obtain ⟨f,e,_⟩ := triple a b c ab bc oa ob oc
  have h (x y : ℝ) : ∃! n, n ∈ sides a b c ∧ half (f n) n x y := by
    simpa only [floors] using e ⌊x⌋ ⌊y⌋ trivial
  refine ⟨f,h,?_,?_,finiteBox f ?_ (fun u v => e u v trivial)⟩
  · intro x y
    obtain ⟨n,hn,l,r,d,t⟩ := (h x y).exists
    exact ⟨n,hn,l,r.le,d,t.le⟩
  · rintro x y n hn m hm ⟨l,r,d,t⟩ ⟨l',r',d',t'⟩
    exact (h x y).unique ⟨hn,l.le,r,d.le,t⟩ ⟨hm,l'.le,r',d'.le,t'⟩
  simp only [sides,Set.mem_union,Set.mem_singleton_iff,evens,Set.mem_ofPred_eq]
  intros; omega

end Triple
