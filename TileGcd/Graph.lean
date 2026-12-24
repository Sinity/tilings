module

public import TileGcd.Net
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum.Basic

@[expose] public section

/-!
# Graphs of levels, and why a successful search excludes them

`Net p bat bt A` is the graph described in `TileGcd.Net`, with `A` its finite
set of edges. `go_sound` is the soundness of the search.
-/

namespace TileGcd.Level
open Finset TileGcd.Search

/-- The pair `{u, w}` with the smaller entry first. -/
def pr (u w : ℕ) : ℕ × ℕ := (min u w, max u w)

lemma pr_eq {u w u' w' : ℕ} (h : pr u w = pr u' w') : u = u' ∧ w = w' ∨ u = w' ∧ w = u' := by
  simp only [pr, Prod.mk.injEq] at h
  omega

lemma pr_comm (u w : ℕ) : pr u w = pr w u := by simp [pr, min_comm, max_comm]

lemma pr_of_lt {e : ℕ × ℕ} (h : e.1 < e.2) : pr e.1 e.2 = e := by
  simp [pr, h.le]

/-- The weight of an edge: `-1` for the board, `1` for a tile. -/
def om (bat : Bool) (bt e : ℕ × ℕ) : ℤ := if bat = true ∧ e = bt then -1 else 1

/-- The contribution of an edge to the flow tested against `δ`. -/
def G {R : Type*} [CommRing R] (ω : ℤ) (δ : ℕ → R) (e : ℕ × ℕ) : R :=
  (ω : R) * (((e.2 : R) - e.1) * (δ e.2 - δ e.1))

structure Net (p : ℕ) (bat : Bool) (bt : ℕ × ℕ) (A : Finset (ℕ × ℕ)) : Prop where
  lt : ∀ e ∈ A, e.1 < e.2
  dist : ∀ e ∈ A, ∀ f ∈ A, e.2 - e.1 = f.2 - f.1 → e = f
  res : ∀ e ∈ A, (e.1 : ZMod p) ≠ e.2
  mod : ∀ v : ℕ, ∑ e ∈ A, G (om bat bt e) (fun w => if w = v then (1 : ZMod p) else 0) e = 0
  real : ∀ ρ : ZMod p,
    ∑ e ∈ A, G (om bat bt e) (fun w : ℕ => if (w : ZMod p) = ρ then (1 : ℤ) else 0) e = 0

variable {p : ℕ} {bat : Bool} {bt : ℕ × ℕ} {A : Finset (ℕ × ℕ)}

lemma G_unit {R : Type*} [CommRing R] {δ : ℕ → R} {e : ℕ × ℕ}
    (h : δ e.2 - δ e.1 = 1 ∨ δ e.2 - δ e.1 = -1) :
    G (om bat bt e) δ e = (e.2 : R) - e.1 ∨ G (om bat bt e) δ e = -((e.2 : R) - e.1) := by
  unfold G om
  rcases h with h | h <;> rw [h] <;> split_ifs <;> simp

lemma G_pr {R : Type*} [CommRing R] (ω : ℤ) (δ : ℕ → R) (u w : ℕ) :
    G ω δ (pr u w) = (ω : R) * (((w : R) - u) * (δ w - δ u)) := by
  unfold G pr
  rcases le_total u w with h | h
  · simp only [min_eq_left h, max_eq_right h]
  · simp only [min_eq_right h, max_eq_left h]
    ring

/-! ## Ends at a level and at a class -/

/-- Total weight of the ends of all edges. -/
def cnt (A : Finset (ℕ × ℕ)) (g : ℕ → ℕ) : ℕ := ∑ e ∈ A, (g e.1 + g e.2)

lemma cnt_mono {g g' : ℕ → ℕ} (h : ∀ w, g w ≤ g' w) : cnt A g ≤ cnt A g' :=
  sum_le_sum fun _ _ => add_le_add (h _) (h _)

lemma cnt_sum (I : Finset ℕ) (g : ℕ → ℕ → ℕ) :
    cnt A (fun w => ∑ i ∈ I, g i w) = ∑ i ∈ I, cnt A (g i) := by
  simp only [cnt]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_add_distrib.symm

private lemma card_le_cnt {P : ℕ → Prop} [DecidablePred P] :
    (A.filter fun e : ℕ × ℕ => P e.1 ∨ P e.2).card ≤ cnt A (fun w => if P w then 1 else 0) := by
  rw [card_filter]
  refine sum_le_sum fun e _ => ?_
  by_cases h1 : P e.1 <;> by_cases h2 : P e.2 <;> simp [h1, h2]

private lemma sum_touch {R : Type*} [CommRing R] {P : ℕ → Prop} [DecidablePred P]
    (h : ∑ e ∈ A, G (om bat bt e) (fun w => if P w then (1 : R) else 0) e = 0) :
    ∑ e ∈ A.filter (fun e : ℕ × ℕ => P e.1 ∨ P e.2),
      G (om bat bt e) (fun w => if P w then (1 : R) else 0) e = 0 := by
  refine Eq.trans ?_ h
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : P e.1 <;> by_cases h2 : P e.2 <;> simp [G, h1, h2]

private lemma unit_of {R : Type*} [CommRing R] {P : ℕ → Prop} [DecidablePred P] {e : ℕ × ℕ}
    (h : P e.1 ∨ P e.2) (hn : ¬ (P e.1 ∧ P e.2)) :
    ((if P e.2 then (1 : R) else 0) - (if P e.1 then (1 : R) else 0) = 1) ∨
    ((if P e.2 then (1 : R) else 0) - (if P e.1 then (1 : R) else 0) = -1) := by
  by_cases h1 : P e.1 <;> by_cases h2 : P e.2 <;> simp_all

/-- A level that is met is met by at least two edges. -/
lemma Net.two_le (N : Net p bat bt A) {v : ℕ} (h : ∃ e ∈ A, e.1 = v ∨ e.2 = v) :
    2 ≤ cnt A (fun w => if w = v then 1 else 0) := by
  refine le_trans ?_ (card_le_cnt (P := fun w => w = v))
  obtain ⟨e, he, hv⟩ := h
  have hpos : 0 < (A.filter fun e : ℕ × ℕ => e.1 = v ∨ e.2 = v).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩⟩
  by_contra hlt
  obtain ⟨f, hf⟩ := card_eq_one.mp (by omega :
    (A.filter fun e : ℕ × ℕ => e.1 = v ∨ e.2 = v).card = 1)
  have hs := sum_touch (P := fun w => w = v) (N.mod v)
  have hfm : f ∈ A.filter fun e : ℕ × ℕ => e.1 = v ∨ e.2 = v := by rw [hf]; simp
  obtain ⟨hfA, hfv⟩ := mem_filter.mp hfm
  rw [hf, sum_singleton] at hs
  have hlt := N.lt f hfA
  have hr := N.res f hfA
  rcases G_unit (bat := bat) (bt := bt) (e := f)
    (δ := fun w => if w = v then (1 : ZMod p) else 0)
    (unit_of (R := ZMod p) (P := fun w => w = v) hfv (by omega)) with e | e
  · exact hr (sub_eq_zero.mp (e.symm.trans hs)).symm
  · exact hr (sub_eq_zero.mp (neg_eq_zero.mp (e.symm.trans hs))).symm

/-- A residue class that is met is met by at least three edges. -/
lemma Net.three_le (N : Net p bat bt A) {ρ : ZMod p}
    (h : ∃ e ∈ A, (e.1 : ZMod p) = ρ ∨ (e.2 : ZMod p) = ρ) :
    3 ≤ cnt A (fun w => if (w : ZMod p) = ρ then 1 else 0) := by
  refine le_trans ?_ (card_le_cnt (P := fun w : ℕ => (w : ZMod p) = ρ))
  obtain ⟨e, he, hv⟩ := h
  have hpos : 0 < (A.filter fun e : ℕ × ℕ => (e.1 : ZMod p) = ρ ∨ (e.2 : ZMod p) = ρ).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩⟩
  have hs := sum_touch (P := fun w : ℕ => (w : ZMod p) = ρ) (N.real ρ)
  have key : ∀ f ∈ A.filter (fun e : ℕ × ℕ => (e.1 : ZMod p) = ρ ∨ (e.2 : ZMod p) = ρ),
      f ∈ A ∧ f.1 < f.2 ∧
      (G (om bat bt f) (fun w : ℕ => if (w : ZMod p) = ρ then (1 : ℤ) else 0) f = (f.2 : ℤ) - f.1 ∨
       G (om bat bt f) (fun w : ℕ => if (w : ZMod p) = ρ then (1 : ℤ) else 0) f =
        -((f.2 : ℤ) - f.1)) := by
    intro f hf
    obtain ⟨hfA, hfv⟩ := mem_filter.mp hf
    exact ⟨hfA, N.lt f hfA, G_unit (e := f)
      (δ := fun w : ℕ => if (w : ZMod p) = ρ then (1 : ℤ) else 0)
      (unit_of (R := ℤ) (P := fun w : ℕ => (w : ZMod p) = ρ) hfv
      (fun hh => N.res f hfA (hh.1.trans hh.2.symm)))⟩
  by_contra hlt
  have hc : (A.filter fun e : ℕ × ℕ => (e.1 : ZMod p) = ρ ∨ (e.2 : ZMod p) = ρ).card = 1 ∨
    (A.filter fun e : ℕ × ℕ => (e.1 : ZMod p) = ρ ∨ (e.2 : ZMod p) = ρ).card = 2 := by omega
  rcases hc with hc | hc
  · obtain ⟨f, hf⟩ := card_eq_one.mp hc
    rw [hf] at key hs
    rw [sum_singleton] at hs
    obtain ⟨-, h1, h2⟩ := key f (by simp)
    omega
  · obtain ⟨f, g, ne, hf⟩ := card_eq_two.mp hc
    rw [hf] at key hs
    rw [sum_pair ne] at hs
    obtain ⟨m1, h1, h2⟩ := key f (by simp)
    obtain ⟨m2, h3, h4⟩ := key g (by simp)
    exact ne (N.dist f m1 g m2 (by omega))

/-! ## Realizations of a partial graph -/

/-- The levels named so far are different, and `t` gives the residues of the
classes, which are different as well. -/
structure Lev (p : ℕ) (cls : List ℕ) (c : ℕ) (l : ℕ → ℕ) (t : ℕ → ZMod p) : Prop where
  inj : ∀ i < cls.length, ∀ j < cls.length, l i = l j → i = j
  clt : ∀ i < cls.length, cl cls i < c
  res : ∀ i < cls.length, t (cl cls i) = (l i : ZMod p)
  tinj : ∀ a < c, ∀ b < c, t a = t b → a = b
  onto : ∀ x < c, ∃ i < cls.length, cl cls i = x

def img (l : ℕ → ℕ) (e : ℕ × ℕ) : ℕ × ℕ := pr (l e.1) (l e.2)

structure Edg (bat : Bool) (bt : ℕ × ℕ) (A : Finset (ℕ × ℕ)) (E : List (ℕ × ℕ)) (n : ℕ)
    (l : ℕ → ℕ) : Prop where
  ord : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n
  mem : ∀ e ∈ E, img l e ∈ A
  wt : ∀ e ∈ E, wt bat e = om bat bt (img l e)
  nd : E.Nodup
  touched : ∀ i < n, ∃ e ∈ E, e.1 = i ∨ e.2 = i
  bat : bat = true → (0, 1) ∈ E ∧ img l (0, 1) = bt

lemma cl_append_lt {cls xs : List ℕ} : ∀ {i : ℕ}, i < cls.length →
    cl (cls ++ xs) i = cl cls i := by
  induction cls with
  | nil => intro i h; simp at h
  | cons y cls ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using h)

lemma cl_append_eq {cls : List ℕ} {x : ℕ} : cl (cls ++ [x]) cls.length = x := by
  induction cls with
  | nil => rfl
  | cons y cls ih => exact ih

lemma mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, max_eq_right h]
  · have : Nat.ble a b = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]
      exact h
    rw [this, Bool.cond_false, max_eq_left (not_le.mp h).le]

lemma beq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]
  exact h

lemma beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := Nat.beq_eq ▸ Iff.rfl

/-- Name a new level. -/
lemma Lev.extend {cls : List ℕ} {c : ℕ} {l : ℕ → ℕ} {t : ℕ → ZMod p} (h : Lev p cls c l t)
    {w : ℕ} (hw : ∀ j < cls.length, w ≠ l j) :
    ∃ x < c + 1, ∃ t', (∀ y < c, t' y = t y) ∧
      Lev p (cls ++ [x]) (max c (x + 1)) (Function.update l cls.length w) t' := by
  have hlen (x : ℕ) : (cls ++ [x]).length = cls.length + 1 := by simp
  have hl {i : ℕ} (hi : i < cls.length) : Function.update l cls.length w i = l i :=
    Function.update_of_ne hi.ne _ _
  have hinj (x : ℕ) : ∀ i < (cls ++ [x]).length, ∀ j < (cls ++ [x]).length,
      Function.update l cls.length w i = Function.update l cls.length w j → i = j := by
    intro i hi j hj e
    rw [hlen] at hi hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [hl hi, hl hj] at e
      exact h.inj i hi j hj e
    · rw [hl hi, Function.update_self] at e
      exact absurd e.symm (hw i hi)
    · rw [hl hj, Function.update_self] at e
      exact absurd e (hw j hj)
    · rfl
  by_cases hx : ∃ x < c, t x = (w : ZMod p)
  · obtain ⟨x, hx, ex⟩ := hx
    have hm : max c (x + 1) = c := by omega
    refine ⟨x, by omega, t, fun _ _ => rfl, hinj x, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hlen] at hi
      rw [hm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [cl_append_lt hi]; exact h.clt i hi
      · rw [cl_append_eq]; exact hx
    · intro i hi
      rw [hlen] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [cl_append_lt hi, hl hi]; exact h.res i hi
      · rw [cl_append_eq, Function.update_self]; exact ex
    · rw [hm]; exact h.tinj
    · rw [hm]
      intro y hy
      obtain ⟨i, hi, e⟩ := h.onto y hy
      exact ⟨i, by rw [hlen]; omega, by rw [cl_append_lt hi]; exact e⟩
  · push Not at hx
    have hm : max c (c + 1) = c + 1 := by omega
    have ht {y : ℕ} (hy : y < c) : Function.update t c (w : ZMod p) y = t y :=
      Function.update_of_ne hy.ne _ _
    refine ⟨c, by omega, Function.update t c (w : ZMod p), fun y hy => ht hy, hinj c,
      ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hlen] at hi
      rw [hm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [cl_append_lt hi]; exact (h.clt i hi).trans (by omega)
      · rw [cl_append_eq]; omega
    · intro i hi
      rw [hlen] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [cl_append_lt hi, hl hi, ht (h.clt i hi)]; exact h.res i hi
      · rw [cl_append_eq, Function.update_self, Function.update_self]
    · rw [hm]
      intro a ha b hb e
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
      · rw [ht ha, ht hb] at e
        exact h.tinj a ha b hb e
      · rw [ht ha, Function.update_self] at e
        exact absurd e (hx a ha)
      · rw [ht hb, Function.update_self] at e
        exact absurd e.symm (hx b hb)
      · rfl
    · rw [hm]
      intro y hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
      · obtain ⟨i, hi, e⟩ := h.onto y hy
        exact ⟨i, by rw [hlen]; omega, by rw [cl_append_lt hi]; exact e⟩
      · exact ⟨cls.length, by rw [hlen]; omega, cl_append_eq⟩

lemma img_congr {l l' : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, l' i = l i) {e : ℕ × ℕ}
    (he : e.1 < e.2 ∧ e.2 < n) : img l' e = img l e := by
  simp only [img, h _ (he.1.trans he.2), h _ he.2]

lemma img_inj {l : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, ∀ j < n, l i = l j → i = j) {e f : ℕ × ℕ}
    (he : e.1 < e.2 ∧ e.2 < n) (hf : f.1 < f.2 ∧ f.2 < n) (hh : img l e = img l f) : e = f := by
  rcases pr_eq hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext (h _ (he.1.trans he.2) _ (hf.1.trans hf.2) h1) (h _ he.2 _ hf.2 h2)
  · have a := h _ (he.1.trans he.2) _ hf.2 h1
    have b := h _ he.2 _ (hf.1.trans hf.2) h2
    omega

/-- Record a new edge, possibly together with new levels. -/
lemma Edg.cons {E : List (ℕ × ℕ)} {n n' a b : ℕ} {l l' : ℕ → ℕ} (h : Edg bat bt A E n l)
    (hn : n ≤ n') (hl : ∀ i < n, l' i = l i)
    (hinj : ∀ i < n', ∀ j < n', l' i = l' j → i = j) (hab : a < b) (hb : b < n')
    (hA : pr (l' a) (l' b) ∈ A) (hE : (a, b) ∉ E) (ht : ∀ i < n', i < n ∨ i = a ∨ i = b) :
    Edg bat bt A ((a, b) :: E) n' l' := by
  have old {e : ℕ × ℕ} (he : e ∈ E) : img l' e = img l e := img_congr hl (h.ord e he)
  refine ⟨?_, ?_, ?_, List.nodup_cons.mpr ⟨hE, h.nd⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hab, hb⟩
    · have := h.ord e he
      omega
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hA
    · rw [old he]; exact h.mem e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · by_cases hbat : bat = true
      · obtain ⟨h01, hbt⟩ := h.bat hbat
        have ne : ((a, b) : ℕ × ℕ) ≠ (0, 1) := fun e => hE (e ▸ h01)
        have ne' : img l' (a, b) ≠ bt := by
          intro e
          rw [← hbt, ← old h01] at e
          have := h.ord _ h01
          exact ne (img_inj hinj ⟨hab, hb⟩ ⟨this.1, this.2.trans_le hn⟩ e)
        have ne2 : ¬ (a = 0 ∧ b = 1) := fun e => ne (Prod.ext e.1 e.2)
        have e1 : Search.wt bat (a, b) = 1 := by
          have e0 : (bat && Nat.beq a 0 && Nat.beq b 1) = false := by
            rw [← Bool.not_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]
            exact fun hh => ne2 ⟨hh.1.2, hh.2⟩
          unfold Search.wt
          simp only [e0, Bool.cond_false]
          rfl
        rw [e1, om, ite_eq_right (fun hh => ne' hh.2)]
      · simp [Search.wt, om, hbat]
    · rw [old he]; exact h.wt e he
  · intro i hi
    rcases ht i hi with hi | rfl | rfl
    · obtain ⟨e, he, hh⟩ := h.touched i hi
      exact ⟨e, List.mem_cons_of_mem _ he, hh⟩
    · exact ⟨_, List.mem_cons_self, Or.inl rfl⟩
    · exact ⟨_, List.mem_cons_self, Or.inr rfl⟩
  · intro hbat
    obtain ⟨h01, hbt⟩ := h.bat hbat
    exact ⟨List.mem_cons_of_mem _ h01, (old h01).trans hbt⟩

/-- A flow over all edges is the flow over the recorded ones, if the others do
not contribute. -/
lemma Edg.transfer {R : Type*} [CommRing R] {E : List (ℕ × ℕ)} {n : ℕ} {l : ℕ → ℕ}
    (h : Edg bat bt A E n l) (hinj : ∀ i < n, ∀ j < n, l i = l j → i = j) (δ : ℕ → R)
    (hc : ∀ f ∈ A, δ f.1 ≠ δ f.2 → ∃ e ∈ E, img l e = f) :
    ∑ f ∈ A, G (om bat bt f) δ f = (E.map fun e => (Search.wt bat e : R) *
      (((l e.2 : R) - l e.1) * (δ (l e.2) - δ (l e.1)))).sum := by
  have inj : Set.InjOn (img l) (E.toFinset : Set (ℕ × ℕ)) := fun e he f hf hh =>
    img_inj hinj (h.ord e (by simpa using he)) (h.ord f (by simpa using hf)) hh
  rw [← List.sum_toFinset _ h.nd]
  have e1 : ∑ e ∈ E.toFinset, ((Search.wt bat e : ℤ) : R) *
      (((l e.2 : R) - l e.1) * (δ (l e.2) - δ (l e.1))) =
      ∑ f ∈ E.toFinset.image (img l), G (om bat bt f) δ f := by
    rw [sum_image inj]
    refine sum_congr rfl fun e he => ?_
    rw [h.wt e (List.mem_toFinset.mp he)]
    exact (G_pr _ _ _ _).symm
  rw [e1]
  symm
  refine sum_subset ?_ fun f hf hn => ?_
  · intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.mp hf
    exact h.mem e (List.mem_toFinset.mp he)
  · have : δ f.1 = δ f.2 := by
      by_contra hne
      obtain ⟨e, he, rfl⟩ := hc f hf hne
      exact hn (mem_image_of_mem _ (List.mem_toFinset.mpr he))
    simp [G, this]

/-! ## Counting ends -/

lemma deg_eq (E : List (ℕ × ℕ)) (i : ℕ) :
    deg E i = (E.map fun e => if e.1 = i ∨ e.2 = i then 1 else 0).sum := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [deg, ih, List.map_cons, List.sum_cons]
    have e1 : (cond (Nat.beq e.1 i) 1 (cond (Nat.beq e.2 i) 1 0) : ℕ) =
        if e.1 = i ∨ e.2 = i then 1 else 0 := by
      by_cases h1 : e.1 = i
      · simp [h1]
      · by_cases h2 : e.2 = i
        · simp [h1, h2]
        · simp [h1, h2, beq_ne]
    rw [e1]
    rfl

lemma needIn_eq (E : List (ℕ × ℕ)) (x : ℕ) (cls : List ℕ) : ∀ k, needIn E x cls k =
    ∑ i ∈ range cls.length, if cl cls i = x then max 2 (deg E (i + k)) else 0 := by
  induction cls with
  | nil => intro k; rfl
  | cons y cls ih =>
    intro k
    have e0 : needIn E x (y :: cls) k =
        (if y = x then max 2 (deg E k) else 0) + needIn E x cls (k + 1) := by
      rw [needIn, mx_eq]
      by_cases h : y = x
      · simp [h]
      · simp [h, beq_ne]
    rw [List.length_cons, sum_range_succ', e0, ih, add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      have : cl (y :: cls) (i + 1) = cl cls i := rfl
      rw [this, show i + (k + 1) = i + 1 + k by ring]
    · simp [cl]

lemma need_eq (E : List (ℕ × ℕ)) (cls : List ℕ) (c : ℕ) :
    need E cls c = ∑ x ∈ range c, max 3 (needIn E x cls 0) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [sum_range_succ, ← ih, ← mx_eq]
    exact Nat.add_comm _ _

lemma need_le (N : Net p bat bt A) {E : List (ℕ × ℕ)} {cls : List ℕ} {c : ℕ} {l : ℕ → ℕ}
    {t : ℕ → ZMod p} (hL : Lev p cls c l t) (hE : Edg bat bt A E cls.length l) :
    need E cls c ≤ 2 * A.card := by
  have hdeg : ∀ i < cls.length, max 2 (deg E i) ≤ cnt A (fun w => if w = l i then 1 else 0) := by
    intro i hi
    refine max_le ?_ ?_
    · obtain ⟨e, he, hh⟩ := hE.touched i hi
      refine N.two_le ⟨img l e, hE.mem e he, ?_⟩
      simp only [img, pr]
      rcases hh with rfl | rfl <;> omega
    · rw [deg_eq, ← List.sum_toFinset _ hE.nd]
      have inj : Set.InjOn (img l) (E.toFinset : Set (ℕ × ℕ)) := fun e he f hf hh =>
        img_inj hL.inj (hE.ord e (by simpa using he)) (hE.ord f (by simpa using hf)) hh
      calc _ ≤ ∑ e ∈ E.toFinset, ((if (img l e).1 = l i then 1 else 0) +
            (if (img l e).2 = l i then 1 else 0)) := by
            refine sum_le_sum fun e _ => ?_
            by_cases hh : e.1 = i ∨ e.2 = i
            · rw [ite_eq_left hh]
              have : (img l e).1 = l i ∨ (img l e).2 = l i := by
                simp only [img, pr]
                rcases hh with rfl | rfl <;> omega
              rcases this with h | h <;> simp [h]
            · simp [hh]
        _ = ∑ f ∈ E.toFinset.image (img l), ((if f.1 = l i then 1 else 0) +
            (if f.2 = l i then 1 else 0)) := (sum_image (f := fun f : ℕ × ℕ =>
              (if f.1 = l i then 1 else 0) + (if f.2 = l i then 1 else 0)) inj).symm
        _ ≤ _ := by
            refine sum_le_sum_of_subset ?_
            intro f hf
            obtain ⟨e, he, rfl⟩ := mem_image.mp hf
            exact hE.mem e (List.mem_toFinset.mp he)
  have hcls : ∀ x < c, max 3 (needIn E x cls 0) ≤
      cnt A (fun w => if (w : ZMod p) = t x then 1 else 0) := by
    intro x hx
    refine max_le ?_ ?_
    · obtain ⟨i, hi, hix⟩ := hL.onto x hx
      obtain ⟨e, he, hh⟩ := hE.touched i hi
      refine N.three_le ⟨img l e, hE.mem e he, ?_⟩
      rw [← hix, hL.res i hi]
      have : (img l e).1 = l i ∨ (img l e).2 = l i := by
        simp only [img, pr]
        rcases hh with rfl | rfl <;> omega
      rcases this with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
    · rw [needIn_eq]
      calc _ ≤ ∑ i ∈ range cls.length,
            cnt A (fun w => if cl cls i = x ∧ w = l i then 1 else 0) := by
            refine sum_le_sum fun i hi => ?_
            by_cases h : cl cls i = x
            · simpa [h] using hdeg i (mem_range.mp hi)
            · simp [h]
        _ = cnt A (fun w => ∑ i ∈ range cls.length, if cl cls i = x ∧ w = l i then 1 else 0) :=
            (cnt_sum _ _).symm
        _ ≤ _ := by
            refine cnt_mono fun w => ?_
            rw [sum_boole, Nat.cast_id]
            by_cases h : ∃ i < cls.length, cl cls i = x ∧ w = l i
            · obtain ⟨i, hi, hix, rfl⟩ := h
              rw [ite_eq_left (by rw [← hix, hL.res i hi])]
              refine card_le_one.mpr fun a ha b hb => ?_
              simp only [mem_filter, mem_range] at ha hb
              exact hL.inj a ha.1 b hb.1 (ha.2.2.symm.trans hb.2.2)
            · rw [filter_eq_empty_iff.mpr]
              · simp
              · intro i hi hh
                exact h ⟨i, mem_range.mp hi, hh⟩
  rw [need_eq]
  calc _ ≤ ∑ x ∈ range c, cnt A (fun w => if (w : ZMod p) = t x then 1 else 0) :=
        sum_le_sum fun x hx => hcls x (mem_range.mp hx)
    _ = cnt A (fun w => ∑ x ∈ range c, if (w : ZMod p) = t x then 1 else 0) := (cnt_sum _ _).symm
    _ ≤ cnt A (fun _ => 1) := by
        refine cnt_mono fun w => ?_
        rw [sum_boole, Nat.cast_id]
        refine card_le_one.mpr fun a ha b hb => ?_
        simp only [mem_filter, mem_range] at ha hb
        exact hL.tinj a ha.1 b hb.1 (ha.2.symm.trans hb.2)
    _ = 2 * A.card := by simp [cnt, mul_comm]

/-! ## The search -/

/-- The state `(v, u, E, cls, c, s)` of the search describes a part of `A`. -/
structure Inv (p : ℕ) (bat : Bool) (bt : ℕ × ℕ) (A : Finset (ℕ × ℕ)) (v u : ℕ)
    (E : List (ℕ × ℕ)) (cls : List ℕ) (c : ℕ) (s : Know) (l : ℕ → ℕ) (t : ℕ → ZMod p) :
    Prop where
  lev : Lev p cls c l t
  edg : Edg bat bt A E cls.length l
  know : Holds p (fun t' => ∀ y < c, t' y = t y) s
  vn : v ≤ cls.length
  bound : ∀ e ∈ E, e.1 < v ∨ e.1 = v ∧ e.2 < u
  closed : ∀ i < cls.length, i < v → ∀ w, pr (l i) w ∈ A →
    ∃ j < cls.length, w = l j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E)
  part : v < cls.length → ∀ j < cls.length, j < u → pr (l v) (l j) ∈ A →
    (v, j) ∈ E ∨ (j, v) ∈ E

lemma Holds.mono {T T' : (ℕ → ZMod p) → Prop} {s : Know} (h : Holds p T s)
    (hT : ∀ t, T' t → T t) : Holds p T' s :=
  ⟨h.m, h.ex, fun q hq => ⟨fun t ht => (h.rows q hq).1 t (hT t ht), (h.rows q hq).2⟩⟩

lemma Net.not_self (N : Net p bat bt A) (u : ℕ) : pr u u ∉ A := fun h => by
  have := N.lt _ h
  simp [pr] at this

/-- The value of the search in terms of its branches. -/
lemma go_succ {K : ℕ} {f : ℕ → ℕ → List (ℕ × ℕ) → List ℕ → ℕ → Know → Bool} {k : ℕ} {chk : Bool}
    {v u : ℕ} {E : List (ℕ × ℕ)} {cls : List ℕ} {c : ℕ} {s : Know} :
    go K bat f (k + 1) chk v u E cls c s = true ↔
      (chk = true ∧ 2 * K < need E cls c) ∨
      (v = cls.length ∧ dead bat E cls c = true ∧ ∀ x < c + 1, ∀ x' < max c (x + 1) + 1,
        x = x' ∨ go K bat f k true v (v + 2) ((v, v + 1) :: E) (cls ++ [x, x'])
          (max (max c (x + 1)) (x' + 1)) s = true) ∨
      (v ≠ cls.length ∧ u < cls.length ∧ go K bat f k false v (u + 1) E cls c s = true ∧
        (cl cls v = cl cls u ∨ go K bat f k true v (u + 1) ((v, u) :: E) cls c s = true)) ∨
      (v ≠ cls.length ∧ ¬ u < cls.length ∧
        (∀ x < c + 1, x = cl cls v ∨ go K bat f k true v (cls.length + 1) ((v, cls.length) :: E)
          (cls ++ [x]) (max c (x + 1)) s = true) ∧
        ∀ s' ∈ add s (flow bat (fun i => Nat.beq i v) (cl cls) E),
          clash c s' = true ∨ go K bat f k false (v + 1) (v + 2) E cls c s' = true) := by
  have hc : ∀ (a _b x y : Bool) (P : Prop), (a = true ↔ P) →
      ((cond a x y) = true ↔ (P ∧ x = true) ∨ (¬ P ∧ y = true)) := by
    intro a _ x y P h
    cases a <;> simp_all
  have h1 : (cond chk (Nat.blt (Nat.mul 2 K) (need E cls c)) false) = true ↔
      (chk = true ∧ 2 * K < need E cls c) := by
    have : Nat.blt (Nat.mul 2 K) (need E cls c) = true ↔ 2 * K < need E cls c :=
      Nat.blt_eq ▸ Iff.rfl
    cases chk
    · simp
    · simp only [Bool.cond_true, this, true_and]
  have h3 : Nat.blt u cls.length = true ↔ u < cls.length := Nat.blt_eq ▸ Iff.rfl
  rw [go, hc _ true _ _ _ h1, hc _ true _ _ _ (beq_iff _ _), hc _ true _ _ _ h3]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    hc _ true _ _ _ (beq_iff _ _), mx_eq]
  have ho : ∀ P Q : Prop, (P ∧ True ∨ ¬ P ∧ Q) ↔ (P ∨ Q) := by
    intro P Q
    by_cases hP : P <;> simp [hP]
  have hs : ∀ P V U A B C : Prop, (P ∨ (V ∧ A ∨ ¬ V ∧ (U ∧ B ∨ ¬ U ∧ C))) ↔
      (P ∨ (V ∧ A) ∨ (¬ V ∧ U ∧ B) ∨ (¬ V ∧ ¬ U ∧ C)) := by
    intro P V U A B C
    by_cases hP : P <;> by_cases hV : V <;> by_cases hU : U <;> simp [hP, hV, hU]
  simp only [ho]
  exact hs _ _ _ _ _ _

/-- The parts of the search together give the whole. -/
lemma go_parts {K M : ℕ} (hM : 0 < M)
    (f : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → ℕ → Know → Bool) : ∀ (k : ℕ) (chk : Bool) (v u : ℕ)
    (E : List (ℕ × ℕ)) (cls : List ℕ) (c : ℕ) (s : Know),
    (∀ i < M, go K bat (f i) k chk v u E cls c s = true) →
    go K bat (fun v u E cls c s => (List.range M).all fun i => f i v u E cls c s)
      k chk v u E cls c s = true := by
  intro k
  induction k with
  | zero =>
    intro chk v u E cls c s h
    simp only [go, List.all_eq_true, List.mem_range]
    exact h
  | succ k ih =>
    intro chk v u E cls c s h
    simp only [go_succ] at h ⊢
    by_cases h1 : chk = true ∧ 2 * K < need E cls c
    · exact Or.inl h1
    right
    by_cases h2 : v = cls.length
    · left
      simp only [h1, h2, false_or, true_and, ne_eq, not_true, false_and, or_false] at h ⊢
      refine ⟨(h 0 hM).1, fun x hx x' hx' => ?_⟩
      by_cases e : x = x'
      · exact Or.inl e
      · exact Or.inr (ih _ _ _ _ _ _ _ fun i hi => ((h i hi).2 x hx x' hx').resolve_left e)
    right
    by_cases h3 : u < cls.length
    · left
      simp only [h1, h2, h3, false_or, true_and, ne_eq, not_true, not_false_eq_true, false_and,
        or_false] at h ⊢
      refine ⟨ih _ _ _ _ _ _ _ fun i hi => (h i hi).1, ?_⟩
      by_cases e : cl cls v = cl cls u
      · exact Or.inl e
      · exact Or.inr (ih _ _ _ _ _ _ _ fun i hi => (h i hi).2.resolve_left e)
    · right
      simp only [h1, h2, h3, false_or, true_and, ne_eq, not_false_eq_true, false_and] at h ⊢
      refine ⟨fun x hx => ?_, fun s' hs' => ?_⟩
      · by_cases e : x = cl cls v
        · exact Or.inl e
        · exact Or.inr (ih _ _ _ _ _ _ _ fun i hi => ((h i hi).1 x hx).resolve_left e)
      · by_cases e : clash c s' = true
        · exact Or.inl e
        · exact Or.inr (ih _ _ _ _ _ _ _ fun i hi => ((h i hi).2 s' hs').resolve_left e)

/-- A search that succeeds excludes every graph that extends its state, if the
same is true of the states where the fuel runs out. -/
theorem go_sound [Fact p.Prime] (hp2 : p ≠ 2) (N : Net p bat bt A) {K : ℕ} (hK : A.card ≤ K) :
    ∀ (f : ℕ → ℕ → List (ℕ × ℕ) → List ℕ → ℕ → Know → Bool),
      (∀ v u E cls c s, f v u E cls c s = true → ∀ l t, ¬ Inv p bat bt A v u E cls c s l t) →
    ∀ (k : ℕ) (chk : Bool) (v u : ℕ) (E : List (ℕ × ℕ)) (cls : List ℕ) (c : ℕ) (s : Know),
      go K bat f k chk v u E cls c s = true → ∀ l t, ¬ Inv p bat bt A v u E cls c s l t := by
  intro f hf0 k
  induction k with
  | zero => intro chk v u E cls c s h; exact hf0 _ _ _ _ _ _ h
  | succ k ih =>
    intro chk v u E cls c s h l t I
    have L := I.lev
    have D := I.edg
    rcases go_succ.mp h with ⟨-, h1⟩ | ⟨hv, hd, hnew⟩ | ⟨h2, hu, hno, hyes⟩ |
      ⟨h2, h3, hnew, hclose⟩
    · -- too many ends
      have := need_le N L D
      omega
    · -- all levels found so far are closed
      by_cases hall : ∀ f ∈ A, ∃ e ∈ E, img l e = f
      · have hl : ∀ x < c,
            dot (fun i => (l i : ℤ)) (flow bat (fun i => Nat.beq (cl cls i) x) id E) = 0 := by
          intro x hx
          have hr := N.real (t x)
          rw [D.transfer L.inj _ (fun f hf _ => hall f hf)] at hr
          rw [dot_flow, ← neg_eq_zero]
          refine Eq.trans ?_ hr
          rw [List.sum_neg, List.map_map]
          congr 1
          refine List.map_congr_left fun e he => ?_
          obtain ⟨h1, h2⟩ := D.ord e he
          have hP : ∀ i < cls.length,
              ((l i : ZMod p) = t x ↔ Nat.beq (cl cls i) x = true) := by
            intro i hi
            rw [← L.res i hi, beq_iff]
            exact ⟨fun e => L.tinj _ (L.clt i hi) _ hx e, fun e => by rw [e]⟩
          simp only [Function.comp, hP _ h2, hP _ (h1.trans h2), id, Int.cast_id]
          ring
        rcases dead_sound hl hd with
          ⟨a, ha, b, hb, e⟩ | ⟨e, he, f, hf, ne, hh⟩
        · have := L.inj a ha b (hb.trans ha) (by exact_mod_cast e)
          omega
        · have me := D.mem e he
          have mf := D.mem f hf
          refine ne (img_inj L.inj (D.ord e he) (D.ord f hf) (N.dist _ me _ mf ?_))
          simp only [img, pr]
          rcases hh with hh | hh <;> omega
      · -- a further component
        push Not at hall
        obtain ⟨f, hf, hfE⟩ := hall
        have hlt := N.lt f hf
        have out : ∀ j < cls.length, ∀ w, pr (l j) w = f → False := by
          intro j hj w hw
          obtain ⟨i, hi, rfl, hh⟩ := I.closed j hj (by omega) w (hw ▸ hf)
          rcases hh with hh | hh
          · exact hfE _ hh hw
          · exact hfE _ hh ((pr_comm _ _).trans hw)
        have o1 : ∀ j < cls.length, f.1 ≠ l j := fun j hj e =>
          out j hj f.2 (by rw [← e]; exact pr_of_lt hlt)
        have o2 : ∀ j < cls.length, f.2 ≠ l j := fun j hj e =>
          out j hj f.1 (by rw [← e, pr_comm]; exact pr_of_lt hlt)
        obtain ⟨x, hx, t1, ht1, L1⟩ := L.extend o1
        have len1 : (cls ++ [x]).length = cls.length + 1 := by simp
        obtain ⟨x', hx', t2, ht2, L2⟩ := L1.extend (w := f.2) (by
          intro j hj
          rw [len1] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · rw [Function.update_of_ne hj.ne]; exact o2 j hj
          · rw [Function.update_self]; omega)
        rw [len1, List.append_assoc] at L2
        set l2 := Function.update (Function.update l cls.length f.1) (cls.length + 1) f.2 with hl2
        have len2 : (cls ++ ([x] ++ [x'])).length = cls.length + 2 := by simp
        have old : ∀ i < cls.length, l2 i = l i := fun i hi => by
          rw [hl2, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have ln : l2 cls.length = f.1 := by
          rw [hl2, Function.update_of_ne (by omega), Function.update_self]
        have ln1 : l2 (cls.length + 1) = f.2 := by rw [hl2, Function.update_self]
        have hedge : pr (l2 cls.length) (l2 (cls.length + 1)) ∈ A := by
          rw [ln, ln1, pr_of_lt hlt]; exact hf
        have c1 : cl (cls ++ ([x] ++ [x'])) cls.length = x := by
          rw [← List.append_assoc, cl_append_lt (by simp), cl_append_eq]
        have c2 : cl (cls ++ ([x] ++ [x'])) (cls.length + 1) = x' := by
          have := cl_append_eq (cls := cls ++ [x]) (x := x')
          rwa [len1, List.append_assoc] at this
        have hne : x ≠ x' := by
          rintro rfl
          have r1 := L2.res cls.length (by omega)
          have r2 := L2.res (cls.length + 1) (by omega)
          rw [c1, ln] at r1
          rw [c2, ln1] at r2
          exact N.res f hf (r1.symm.trans r2)
        have hgo := (hnew x hx x' hx').resolve_left hne
        refine ih _ _ _ _ _ _ _ hgo l2 t2 ⟨L2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hv]
          change Edg bat bt A _ (cls ++ ([x] ++ [x'])).length l2
          rw [len2]
          refine D.cons (by omega) old (by rw [← len2]; exact L2.inj) (by omega) (by omega) hedge
            ?_ (fun i hi => by omega)
          intro hm
          have : cls.length + 1 < cls.length := (D.ord _ hm).2
          omega
        · refine I.know.mono fun t' ht' y hy => ?_
          rw [ht' y (by omega), ht2 y (by omega), ht1 y hy]
        · change v ≤ (cls ++ ([x] ++ [x'])).length
          omega
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact Or.inr ⟨rfl, by simp⟩
          · have := D.ord e he
            omega
        · change ∀ i < (cls ++ ([x] ++ [x'])).length, _
          intro i _ hiv w hw
          rw [old i (by omega)] at hw
          obtain ⟨j, hj, e, hh⟩ := I.closed i (by omega) hiv w hw
          exact ⟨j, by change j < (cls ++ ([x] ++ [x'])).length; omega, by rw [old j hj]; exact e,
            hh.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
        · change _ → ∀ j < (cls ++ ([x] ++ [x'])).length, _
          intro _ j hj _ hw
          rw [len2] at hj
          rw [hv] at hw
          rcases (by omega : j < cls.length ∨ j = cls.length ∨ j = cls.length + 1) with
            hj | rfl | rfl
          · rw [old j hj, pr_comm] at hw
            obtain ⟨i, hi, e, -⟩ := I.closed j hj (by omega) _ hw
            rw [ln] at e
            exact absurd e (o1 i hi)
          · exact absurd hw (N.not_self _)
          · rw [hv]
            exact Or.inl List.mem_cons_self
    · -- is `v` adjacent to `u`?
      have hv : v < cls.length := lt_of_le_of_ne I.vn h2
      by_cases hadj : pr (l v) (l u) ∈ A ∧ (v, u) ∉ E ∧ (u, v) ∉ E
      · obtain ⟨hA, hn1, hn2⟩ := hadj
        have hne : v ≠ u := by rintro rfl; exact N.not_self _ hA
        have hvu : v < u := by
          by_contra hlt
          obtain ⟨j, hj, e, hh⟩ := I.closed u hu (by omega) (l v) (by rw [pr_comm]; exact hA)
          have := L.inj _ hv _ hj e
          subst this
          exact hh.elim hn2 hn1
        have hc : cl cls v ≠ cl cls u := by
          intro e
          have r1 := L.res v hv
          rw [e, L.res u hu] at r1
          have := N.res _ hA
          simp only [pr] at this
          rcases le_total (l v) (l u) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at this; exact this r1.symm
          · rw [min_eq_right hle, max_eq_left hle] at this; exact this r1
        have hgo := hyes.resolve_left hc
        refine ih _ _ _ _ _ _ _ hgo l t ⟨L, ?_, I.know, I.vn, ?_, ?_, ?_⟩
        · exact D.cons le_rfl (fun _ _ => rfl) L.inj hvu hu hA hn1 (fun i hi => Or.inl hi)
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩
          · have := I.bound e he
            omega
        · intro i hi hiv w hw
          obtain ⟨j, hj, e, hh⟩ := I.closed i hi hiv w hw
          exact ⟨j, hj, e, hh.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
        · intro _ j hj hju hw
          rcases Nat.lt_succ_iff_lt_or_eq.mp hju with hju | rfl
          · exact (I.part hv j hj hju hw).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
          · exact Or.inl List.mem_cons_self
      · refine ih _ _ _ _ _ _ _ hno l t ⟨L, D, I.know, I.vn, ?_, I.closed, ?_⟩
        · intro e he
          have := I.bound e he
          omega
        · intro _ j hj hju hw
          rcases Nat.lt_succ_iff_lt_or_eq.mp hju with hju | rfl
          · exact I.part hv j hj hju hw
          · by_contra hcon
            push Not at hcon
            exact hadj ⟨hw, hcon⟩
    · -- is there a further neighbour of `v`?
      have hu : cls.length ≤ u := not_lt.mp h3
      have hv : v < cls.length := lt_of_le_of_ne I.vn h2
      by_cases hw : ∃ w, pr (l v) w ∈ A ∧ ∀ j < cls.length, w ≠ l j
      · obtain ⟨w, hwA, hwn⟩ := hw
        obtain ⟨x, hx, t1, ht1, L1⟩ := L.extend hwn
        have len1 : (cls ++ [x]).length = cls.length + 1 := by simp
        set l1 := Function.update l cls.length w with hl1
        have old : ∀ i < cls.length, l1 i = l i := fun i hi => Function.update_of_ne hi.ne _ _
        have ln : l1 cls.length = w := Function.update_self _ _ _
        have hA : pr (l1 v) (l1 cls.length) ∈ A := by rw [old v hv, ln]; exact hwA
        have hc : x ≠ cl cls v := by
          intro e
          have r1 := L1.res v (by omega)
          have r2 := L1.res cls.length (by omega)
          rw [cl_append_lt hv, ← e] at r1
          rw [cl_append_eq] at r2
          have := N.res _ hA
          simp only [pr] at this
          rcases le_total (l1 v) (l1 cls.length) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at this; exact this (r1.symm.trans r2)
          · rw [min_eq_right hle, max_eq_left hle] at this; exact this (r2.symm.trans r1)
        have hgo := (hnew x hx).resolve_left hc
        refine ih _ _ _ _ _ _ _ hgo l1 t1 ⟨L1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [len1]
          refine D.cons (by omega) old (by rw [← len1]; exact L1.inj) hv (by omega) hA ?_
            (fun i hi => by omega)
          intro hm
          exact absurd (D.ord _ hm).2 (lt_irrefl _)
        · refine I.know.mono fun t' ht' y hy => ?_
          rw [ht' y (by omega), ht1 y hy]
        · omega
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩
          · have := D.ord e he
            have := I.bound e he
            omega
        · intro i _ hiv w' hw'
          rw [old i (by omega)] at hw'
          obtain ⟨j, hj, e, hh⟩ := I.closed i (by omega) hiv w' hw'
          exact ⟨j, by omega, by rw [old j hj]; exact e,
            hh.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
        · intro _ j hj _ hw'
          rw [len1] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · rw [old v hv, old j hj] at hw'
            exact (I.part hv j hj (by omega) hw').imp
              (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
          · exact Or.inl List.mem_cons_self
      · -- `v` is closed, so its law can be used
        push Not at hw
        have hin : ∀ w, pr (l v) w ∈ A →
            ∃ j < cls.length, w = l j ∧ ((v, j) ∈ E ∨ (j, v) ∈ E) := by
          intro w hwA
          obtain ⟨j, hj, rfl⟩ := hw w hwA
          exact ⟨j, hj, rfl, I.part hv j hj (by omega) hwA⟩
        have law : ∀ t', (∀ y < c, t' y = t y) →
            dot t' (flow bat (fun i => Nat.beq i v) (cl cls) E) = 0 := by
          intro t' ht'
          have hr := N.mod (l v)
          rw [D.transfer L.inj _ ?_] at hr
          · rw [dot_flow, ← neg_eq_zero]
            refine Eq.trans ?_ hr
            rw [List.sum_neg, List.map_map]
            congr 1
            refine List.map_congr_left fun e he => ?_
            obtain ⟨h1, h2⟩ := D.ord e he
            have hP : ∀ i < cls.length, (l i = l v ↔ Nat.beq i v = true) := by
              intro i hi
              rw [beq_iff]
              exact ⟨fun e => L.inj _ hi _ hv e, fun e => by rw [e]⟩
            have hT : ∀ i < cls.length, t' (cl cls i) = (l i : ZMod p) := fun i hi => by
              rw [ht' _ (L.clt i hi), L.res i hi]
            simp only [Function.comp, hP _ h2, hP _ (h1.trans h2), hT _ h2, hT _ (h1.trans h2)]
            ring
          · intro f hf hne
            have hflt := N.lt f hf
            have : f.1 = l v ∨ f.2 = l v := by
              by_contra hcon
              push Not at hcon
              exact hne (by simp [hcon.1, hcon.2])
            rcases this with e | e
            · obtain ⟨j, _, ej, hh⟩ := hin f.2 (by rw [← e, pr_of_lt hflt]; exact hf)
              rcases hh with hh | hh
              · exact ⟨_, hh, by rw [img]; simp only; rw [← e, ← ej, pr_of_lt hflt]⟩
              · exact ⟨_, hh, by rw [img]; simp only; rw [← e, ← ej, pr_comm, pr_of_lt hflt]⟩
            · obtain ⟨j, _, ej, hh⟩ := hin f.1 (by rw [← e, pr_comm, pr_of_lt hflt]; exact hf)
              rcases hh with hh | hh
              · exact ⟨_, hh, by rw [img]; simp only; rw [← e, ← ej, pr_comm, pr_of_lt hflt]⟩
              · exact ⟨_, hh, by rw [img]; simp only; rw [← e, ← ej, pr_of_lt hflt]⟩
        obtain ⟨s', hs', H'⟩ := add_sound hp2 I.know law
        rcases hclose s' hs' with hcl | hgo
        · obtain ⟨a, ha, b, hb, e⟩ := clash_sound H' (t := t) (fun _ _ => rfl) hcl
          have := L.tinj a ha b (hb.trans ha) e
          omega
        · refine ih _ _ _ _ _ _ _ hgo l t ⟨L, D, H', hv, ?_, ?_, ?_⟩
          · intro e he
            have := I.bound e he
            omega
          · intro i hi hiv w hwA
            rcases Nat.lt_succ_iff_lt_or_eq.mp hiv with hiv | rfl
            · exact I.closed i hi hiv w hwA
            · exact hin w hwA
          · intro hv1 j hj hjv hwA
            rcases (by omega : j < v ∨ j = v ∨ j = v + 1) with h | rfl | rfl
            · rw [pr_comm] at hwA
              obtain ⟨i, hi, e, hh⟩ := I.closed j hj h _ hwA
              have := L.inj _ hv1 _ hi e
              subst this
              exact hh.symm
            · rw [pr_comm] at hwA
              obtain ⟨i, hi, e, hh⟩ := hin _ hwA
              have := L.inj _ hv1 _ hi e
              subst this
              exact hh.symm
            · exact absurd hwA (N.not_self _)

/-- If all parts of the search succeed, the initial state is impossible. -/
theorem parts_sound [Fact p.Prime] (hp2 : p ≠ 2) (N : Net p bat bt A) {K : ℕ} (hK : A.card ≤ K)
    {d M : ℕ} (hM : 0 < M) (h : ∀ i < M, part K bat d M i = true) (l : ℕ → ℕ) (t : ℕ → ZMod p) :
    ¬ Inv p bat bt A 0 2 [(0, 1)] [0, 1] 2 ⟨0, [2], []⟩ l t := by
  refine go_sound hp2 N hK _ ?_ d true _ _ _ _ _ _ (go_parts hM _ _ _ _ _ _ _ _ _ h) l t
  intro v u E cls c s hall
  have hlt : Nat.mod (hashE E (hashC cls 1)) M < M := Nat.mod_lt _ hM
  have := List.all_eq_true.mp hall _ (List.mem_range.mpr hlt)
  simp only [(beq_iff _ _).mpr rfl, Bool.cond_true] at this
  exact go_sound hp2 N hK _ (fun _ _ _ _ _ _ h => by simp at h) _ _ _ _ _ _ _ _ this

end TileGcd.Level
