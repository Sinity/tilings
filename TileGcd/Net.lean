module

public import TileGcd.Search
public import TileGcd.Mod3
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# Soundness of the search over level graphs

Look at one axis only. Every nonmultiple of `p` joins two horizontal levels of
the board, namely the heights of its lower and upper side. This gives a finite
graph on the natural numbers (`Net`) with two laws.

* `mod`: at every single level the signed sides sum to zero modulo `p`.
* `real`: over every residue class of levels the signed sides sum to zero
  exactly, because a tile whose side is a multiple of `p` starts and ends in
  the same class.

If `p` does not divide the side of the board, the board itself is added as an
edge of weight `-1`. Different edges have different lengths because the tiles
have different sides. `go_sound` shows that a successful run of `Search.go`
excludes all such graphs with a bounded number of edges.
-/

namespace TileGcd.Level
open Finset TileGcd.Search

/-! ## Rows as linear forms -/

lemma z0_iff (a : ℤ) : z0 a = true ↔ a = 0 := by
  cases a with
  | ofNat n => simp [z0]
  | negSucc n => simp [z0]

lemma int_add (a b : ℤ) : Int.add a b = a + b := rfl
lemma int_mul (a b : ℤ) : Int.mul a b = a * b := rfl
lemma int_neg (a : ℤ) : Int.neg a = -a := rfl
lemma int_emod (a b : ℤ) : Int.emod a b = a % b := rfl

section rows
variable {R : Type*} [CommRing R]

/-- The value of a row at the point `t`. -/
def dot : (ℕ → R) → List ℤ → R
  | _, [] => 0
  | t, a :: r => (a : R) * t 0 + dot (fun i => t (i + 1)) r

lemma dot_bump (r : List ℤ) : ∀ (i : ℕ) (a : ℤ) (t : ℕ → R),
    dot t (bump r i a) = dot t r + (a : R) * t i := by
  induction r with
  | nil =>
    intro i
    induction i with
    | zero => intro a t; simp [bump, dot]
    | succ i ih => intro a t; simp [bump, dot, ih]
  | cons b r ih =>
    intro i a t
    cases i with
    | zero => simp [bump, dot]; ring
    | succ i => simp [bump, dot, ih]; ring

lemma dot_scl (b : ℤ) (s : List ℤ) : ∀ t : ℕ → R, dot t (scl b s) = (b : R) * dot t s := by
  induction s with
  | nil => intro t; simp [scl, dot]
  | cons y s ih => intro t; simp [scl, dot, ih]; ring

lemma dot_comb (a b : ℤ) (r : List ℤ) : ∀ (s : List ℤ) (t : ℕ → R),
    dot t (comb a b r s) = (a : R) * dot t r + (b : R) * dot t s := by
  induction r with
  | nil => intro s t; simp [comb, dot, dot_scl]
  | cons x r ih =>
    intro s t
    cases s with
    | nil => simp [comb, dot, ih]; ring
    | cons y s => simp [comb, dot, ih]; ring

lemma dot_nrm {m : ℕ} (hm : (m : R) = 0) (r : List ℤ) (t : ℕ → R) :
    dot t (nrm m r) = dot t r := by
  cases m with
  | zero => rfl
  | succ k =>
    change dot t (nrmGo ((k + 1 : ℕ) : ℤ) r) = dot t r
    induction r generalizing t with
    | nil => rfl
    | cons a r ih =>
      have e : ((a % ((k + 1 : ℕ) : ℤ) : ℤ) : R) = a := by
        rw [Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hm]
        ring
      simp only [nrmGo, dot, ih, int_emod, e]

lemma dot_isZero (r : List ℤ) : ∀ t : ℕ → R, isZero r = true → dot t r = 0 := by
  induction r with
  | nil => intro t _; rfl
  | cons a r ih =>
    intro t h
    simp only [isZero, Bool.cond_false_right, Bool.and_eq_true, z0_iff] at h
    simp [dot, h.1, ih _ h.2]

lemma dot_diff (a b : ℕ) (t : ℕ → R) : dot t (diff a b) = t a - t b := by
  simp [diff, dot_bump, dot]
  ring

/-- Reduction multiplies the value by a nonzero factor. -/
lemma red_dot [IsDomain R] {m : ℕ} (hm : (m : R) = 0) {t : ℕ → R}
    (rows : List (ℕ × List ℤ))
    (h : ∀ q ∈ rows, dot t q.2 = 0 ∧ ((coef q.2 q.1 : ℤ) : R) ≠ 0) :
    ∀ x, ∃ D : R, D ≠ 0 ∧ dot t (red m rows x) = D * dot t x := by
  induction rows with
  | nil => intro x; exact ⟨1, one_ne_zero, by simp [red]⟩
  | cons q rows ih =>
    intro x
    have ih := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    obtain ⟨h0, h1⟩ := h q List.mem_cons_self
    rw [red]
    by_cases hb : z0 (coef x q.1) = true
    · rw [hb]
      exact ih x
    · rw [Bool.not_eq_true] at hb
      rw [hb]
      obtain ⟨D, hD, e⟩ := ih (nrm m (comb (coef q.2 q.1) (Int.neg (coef x q.1)) x q.2))
      refine ⟨D * ((coef q.2 q.1 : ℤ) : R), mul_ne_zero hD h1, ?_⟩
      rw [Bool.cond_false, e, dot_nrm hm, dot_comb, h0]
      ring

/-- The rows hold at every point of `T` and their pivots do not vanish. -/
def Rows (T : (ℕ → R) → Prop) (rows : List (ℕ × List ℤ)) : Prop :=
  ∀ q ∈ rows, (∀ t, T t → dot t q.2 = 0) ∧ ((coef q.2 q.1 : ℤ) : R) ≠ 0

lemma Rows.at {T : (ℕ → R) → Prop} {rows : List (ℕ × List ℤ)} (h : Rows T rows)
    {t : ℕ → R} (ht : T t) :
    ∀ q ∈ rows, dot t q.2 = 0 ∧ ((coef q.2 q.1 : ℤ) : R) ≠ 0 :=
  fun q hq => ⟨(h q hq).1 t ht, (h q hq).2⟩

lemma Rows.snoc [IsDomain R] {T : (ℕ → R) → Prop} {rows : List (ℕ × List ℤ)}
    (h : Rows T rows) {m : ℕ} (hm : (m : R) = 0) {x : List ℤ} (hx : ∀ t, T t → dot t x = 0)
    {j : ℕ} (hj : ((coef (red m rows x) j : ℤ) : R) ≠ 0) :
    Rows T (rows ++ [(j, red m rows x)]) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact h q hq
  · rw [List.mem_singleton.mp hq]
    refine ⟨fun t ht => ?_, hj⟩
    obtain ⟨D, -, e⟩ := red_dot hm rows (h.at ht) x
    exact e.trans (by rw [hx t ht, mul_zero])

lemma addKnown_rows [IsDomain R] {T : (ℕ → R) → Prop} {rows : List (ℕ × List ℤ)}
    (h : Rows T rows) {m : ℕ} (hm : (m : R) = 0)
    (hu : ∀ a : ℤ, a % (m : ℤ) ≠ 0 → (a : R) ≠ 0) {x : List ℤ}
    (hx : ∀ t, T t → dot t x = 0) (ex : List ℕ) :
    Rows T (addKnown m ex rows x).rows := by
  unfold addKnown
  simp only
  split_ifs with h0
  · exact h
  · exact h.snoc hm (fun t ht => (dot_nrm hm x t).trans (hx t ht))
      (hu _ (by simpa using h0))

lemma red_zero [IsDomain R] {T : (ℕ → R) → Prop} {rows : List (ℕ × List ℤ)}
    (h : Rows T rows) {m : ℕ} (hm : (m : R) = 0) {t : ℕ → R} (ht : T t) {x : List ℤ}
    (hz : isZero (red m rows x) = true) : dot t x = 0 := by
  obtain ⟨D, hD, e⟩ := red_dot hm rows (h.at ht) x
  rw [dot_isZero _ _ hz] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hD

/-- The value of a flow row. -/
lemma dot_flow (bat : Bool) (P : ℕ → Bool) (f : ℕ → ℕ) (T : ℕ → R) (E : List (ℕ × ℕ)) :
    dot T (flow bat P f E) = (E.map fun e => (wt bat e : R) *
      (((if P e.1 then 1 else 0) - (if P e.2 then 1 else 0)) * (T (f e.2) - T (f e.1)))).sum := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.map_cons, List.sum_cons, ← ih, flow]
    generalize flow bat P f E = r
    generalize wt bat e = w
    cases P e.1 <;> cases P e.2 <;>
      simp only [Bool.cond_true, Bool.cond_false, dot_bump, int_neg, Int.cast_neg,
        Bool.false_eq_true, ite_true, ite_false] <;> ring

end rows

/-! ## Knowledge about the prime -/

/-- `s` holds for the prime `p` and all residue assignments in `T`. -/
structure Holds (p : ℕ) (T : (ℕ → ZMod p) → Prop) (s : Know) : Prop where
  m : s.m = 0 ∨ s.m = p
  ex : p ∉ s.ex
  rows : Rows T s.rows

variable {p : ℕ}

lemma Holds.cast {T : (ℕ → ZMod p) → Prop} {s : Know} (h : Holds p T s) :
    ((s.m : ℕ) : ZMod p) = 0 := by
  rcases h.m with e | e <;> rw [e] <;> simp

lemma smooth (pp : p.Prime) (hp2 : p ≠ 2) {a : ℕ}
    (ha : 614889782588491410 ^ 12 % a = 0) (hd : p ∣ a) : p ∈ oddPrimes := by
  have h1 : p ∣ 614889782588491410 :=
    pp.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero ha))
  have e : (614889782588491410 : ℕ) = (2 :: oddPrimes).prod := by decide +kernel
  rw [e] at h1
  obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime pp).dvd_prod_iff.mp h1
  have hall : ∀ q ∈ 2 :: oddPrimes, q.Prime := by
    intro q hq
    simp only [oddPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> norm_num
  have := (Nat.prime_dvd_prime_iff_eq pp (hall q hq)).mp hpq
  subst this
  exact (List.mem_cons.mp hq).resolve_left hp2

lemma known_unit [Fact p.Prime] (a : ℤ) (h : a % (p : ℤ) ≠ 0) : (a : ZMod p) ≠ 0 :=
  fun e => h (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp e))

theorem add_sound [Fact p.Prime] (hp2 : p ≠ 2) {T : (ℕ → ZMod p) → Prop} {s : Know}
    (h : Holds p T s) {x : List ℤ} (hx : ∀ t, T t → dot t x = 0) :
    ∃ s' ∈ add s x, Holds p T s' := by
  have pp : p.Prime := Fact.out
  unfold add
  simp only
  split_ifs with h0 h1 h2
  · exact ⟨s, by simp, h⟩
  · by_cases hd : ((coef (red 0 s.rows x) (piv (red 0 s.rows x)) : ℤ) : ZMod p) = 0
    · have hdvd := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hd)
      have hmem := smooth pp hp2 (by simpa using h2) hdvd
      refine ⟨addKnown p s.ex s.rows x, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨hmem, ?_⟩, rfl⟩), ?_⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not]
        exact ⟨Nat.mod_eq_zero_of_dvd hdvd, h.ex⟩
      · refine ⟨Or.inr ?_, ?_, addKnown_rows h.rows (by simp) known_unit hx _⟩
        · unfold addKnown; simp only; split_ifs <;> rfl
        · unfold addKnown; simp only; split_ifs <;> exact h.ex
    · refine ⟨_, List.mem_cons_self, Or.inl rfl, ?_, h.rows.snoc (by simp) hx hd⟩
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · have := (List.mem_filter.mp hm).2
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
          (Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero this.1)))
      · exact h.ex hm
  · exact ⟨s, by simp, h⟩
  · have hm : s.m = p := h.m.resolve_left (by simpa using h0)
    refine ⟨_, List.mem_singleton_self _, Or.inr ?_, ?_, ?_⟩
    · unfold addKnown; simp only; split_ifs <;> exact hm
    · unfold addKnown; simp only; split_ifs <;> exact h.ex
    · rw [hm]
      exact addKnown_rows h.rows (by simp) known_unit hx _

lemma anyPair_true {c : ℕ} {f : ℕ → ℕ → Bool} (h : anyPair c f = true) :
    ∃ a < c, ∃ b < a, f a b = true := by
  simp only [anyPair, List.any_eq_true, List.mem_range] at h
  exact h

theorem clash_sound [Fact p.Prime] {T : (ℕ → ZMod p) → Prop} {s : Know}
    (h : Holds p T s) {t : ℕ → ZMod p} (ht : T t) {c : ℕ} (hc : clash c s = true) :
    ∃ a < c, ∃ b < a, t a = t b := by
  obtain ⟨a, ha, b, hb, hz⟩ := anyPair_true hc
  refine ⟨a, ha, b, hb, ?_⟩
  have := red_zero h.rows h.cast ht hz
  rw [dot_nrm h.cast, dot_diff] at this
  exact sub_eq_zero.mp this

theorem dead_sound {bat : Bool} {E : List (ℕ × ℕ)} {cls : List ℕ} {c : ℕ} {l : ℕ → ℤ}
    (hl : ∀ x < c, dot l (flow bat (fun i => Nat.beq (cl cls i) x) id E) = 0)
    (hd : dead bat E cls c = true) :
    (∃ a < cls.length, ∃ b < a, l a = l b) ∨
    ∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧
      (l e.1 - l e.2 = l f.1 - l f.2 ∨ l e.1 - l e.2 = -(l f.1 - l f.2)) := by
  have hr : ∀ (xs : List ℕ) (rows : List (ℕ × List ℤ)), (∀ x ∈ xs, x < c) →
      Rows (fun t => t = l) rows → Rows (fun t => t = l) (realRows bat E cls xs rows) := by
    intro xs
    induction xs with
    | nil => intro rows _ h; exact h
    | cons x xs ih =>
      intro rows hx h
      refine ih _ (fun x' hx' => hx x' (List.mem_cons_of_mem _ hx')) ?_
      refine addKnown_rows h (by simp) (fun a ha => by simpa using ha) ?_ []
      rintro t rfl
      exact hl x (hx x List.mem_cons_self)
  have hR := hr (List.range c) [] (fun x hx => List.mem_range.mp hx) (fun q hq => by simp at hq)
  have z : ((0 : ℕ) : ℤ) = 0 := rfl
  simp only [dead, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hd
  rcases hd with hd | ⟨e, he, f, hf, ne, hd | hd⟩
  · left
    obtain ⟨a, ha, b, hb, hz⟩ := anyPair_true hd
    have := red_zero hR z rfl hz
    rw [dot_diff] at this
    exact ⟨a, ha, b, hb, sub_eq_zero.mp this⟩
  · right
    have := red_zero hR z rfl hd
    rw [dot_comb, dot_diff, dot_diff] at this
    push_cast at this
    exact ⟨e, he, f, hf, ne, Or.inr (by linarith)⟩
  · right
    have := red_zero hR z rfl hd
    rw [dot_comb, dot_diff, dot_diff] at this
    push_cast at this
    exact ⟨e, he, f, hf, ne, Or.inl (by linarith)⟩

end TileGcd.Level
