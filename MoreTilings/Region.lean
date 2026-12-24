module

public import MoreTilings.Quadrant
import Mathlib.Tactic

/-!
# Which unbounded rectilinear regions can be tiled

A region is a set `R` of unit cells. It has finitely many edges if `R u v` only depends on
the coordinates cut to an interval `[-B, B]`. `tile_region` tiles a scaled copy of every
infinite region without a half-strip end. `Strip` proves the converse.

Far up, the region is a union of vertical strips. If none of them is a half-strip end, it
is a left ray and a right ray (`rays`). The same in the other three directions shows that
outside a box the region consists of at most four quarter-planes.
-/

@[expose] public section

namespace MoreTilings
open Finset SquareTilings

/-- `u` cut to the interval `[-B, B]`. -/
def clamp (B : ℕ) (u : ℤ) : ℤ := max (-B) (min u B)

/-- All edges of the region `R` lie on the lines `|x| ≤ B` and `|y| ≤ B`. -/
def EdgesWithin (B : ℕ) (R : ℤ → ℤ → Prop) : Prop :=
  ∀ u v, R u v ↔ R (clamp B u) (clamp B v)

/-- The cells `[a, b)` form a finite maximal run of `T`. -/
def IsRun (T : ℤ → Prop) (a b : ℤ) : Prop :=
  a < b ∧ ¬ T (a - 1) ∧ ¬ T b ∧ ∀ u, a ≤ u → u < b → T u

/-- Some end of the region is a half-strip, in one of the four directions. -/
def HasHalfStrip (R : ℤ → ℤ → Prop) : Prop :=
  ∃ a b h : ℤ, (∀ v ≥ h, IsRun (fun u => R u v) a b) ∨ (∀ v ≤ h, IsRun (fun u => R u v) a b) ∨
    (∀ u ≥ h, IsRun (fun v => R u v) a b) ∨ (∀ u ≤ h, IsRun (fun v => R u v) a b)

/-- A set of integers without finite maximal run is a left ray and a right ray. -/
theorem rays {T : ℤ → Prop} {B : ℕ} (hT : ∀ u, T u ↔ T (clamp B u))
    (hno : ∀ a b, ¬ IsRun T a b) : ∃ l : Bool → ℤ, l false ≤ l true ∧
      (∀ s, -(B : ℤ) ≤ l s ∧ l s ≤ B) ∧
      ∀ u, T u ↔ (T (-B) ∧ u < l false) ∨ (T B ∧ l true ≤ u) := by
  classical
  have low (u : ℤ) (hu : u ≤ -B) : T u ↔ T (-B) := by
    rw [hT u, show clamp B u = -B by unfold clamp; omega]
  have high (u : ℤ) (hu : (B : ℤ) ≤ u) : T u ↔ T B := by
    rw [hT u, show clamp B u = B by unfold clamp; omega]
  -- the complement is convex
  have conv (p r q : ℤ) (hp : ¬ T p) (hq : ¬ T q) (hpr : p < r) (hrq : r < q) : ¬ T r := by
    intro hr
    obtain ⟨a, ⟨ha, har⟩, hamax⟩ := Int.exists_greatest_of_bdd (P := fun a => ¬ T a ∧ a < r)
      ⟨r, fun z hz => hz.2.le⟩ ⟨p, hp, hpr⟩
    obtain ⟨b, ⟨hb, hrb⟩, hbmin⟩ := Int.exists_least_of_bdd (P := fun b => ¬ T b ∧ r < b)
      ⟨r, fun z hz => hz.2.le⟩ ⟨q, hq, hrq⟩
    refine hno (a + 1) b ⟨by omega, by simpa using ha, hb, fun u h1 h2 => ?_⟩
    by_contra hu
    rcases lt_trichotomy u r with h | rfl | h
    · have := hamax u ⟨hu, h⟩
      omega
    · exact hu hr
    · have := hbmin u ⟨hu, h⟩
      omega
  by_cases hall : ∀ u, T u
  · exact ⟨fun _ => 0, le_rfl, fun _ => ⟨by simp, by simp⟩, fun u => by simp [hall]; omega⟩
  push Not at hall
  obtain ⟨z, hz⟩ := hall
  -- the end points of the complement, or of `[-B, B)` where there is no ray
  have hl : ∃ l : ℤ, -(B : ℤ) ≤ l ∧ l ≤ B ∧ (T (-B) → ¬ T l ∧ ∀ u < l, T u) ∧
      (¬ T (-B) → l = -B) := by
    by_cases h : T (-B)
    · obtain ⟨l, hl, hmin⟩ := Int.exists_least_of_bdd (P := fun u => ¬ T u)
        ⟨-B, fun u hu => by by_contra hlt; exact hu ((low u (by omega)).2 h)⟩ ⟨z, hz⟩
      refine ⟨l, ?_, ?_, fun _ => ⟨hl, fun u hu => ?_⟩, fun h' => absurd h h'⟩
      · by_contra hlt; exact hl ((low l (by omega)).2 h)
      · by_contra hlt
        have h1 : ¬ T B := fun h2 => hl ((high l (by omega)).2 h2)
        have := hmin B h1
        omega
      · by_contra h1
        have := hmin u h1
        omega
    · exact ⟨-B, le_rfl, by omega, fun h' => absurd h' h, fun _ => rfl⟩
  have hr : ∃ r : ℤ, -(B : ℤ) ≤ r ∧ r ≤ B ∧ (T B → ¬ T (r - 1) ∧ ∀ u ≥ r, T u) ∧
      (¬ T B → r = B) := by
    by_cases h : T B
    · obtain ⟨r, hr, hmax⟩ := Int.exists_greatest_of_bdd (P := fun u => ¬ T u)
        ⟨B, fun u hu => by by_contra hlt; exact hu ((high u (by omega)).2 h)⟩ ⟨z, hz⟩
      refine ⟨r + 1, ?_, ?_, fun _ => ⟨by simpa using hr, fun u hu => ?_⟩, fun h' => absurd h h'⟩
      · by_contra hlt
        have h1 : ¬ T (-B) := fun h2 => hr ((low r (by omega)).2 h2)
        have := hmax _ h1
        omega
      · by_contra hlt; exact hr ((high r (by omega)).2 h)
      · by_contra h1
        have := hmax u h1
        omega
    · exact ⟨B, by omega, le_rfl, fun h' => absurd h' h, fun _ => rfl⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := hl
  obtain ⟨r, r1, r2, r3, r4⟩ := hr
  refine ⟨fun s => if s then r else l, ?_, fun s => by cases s <;> simp [l1, l2, r1, r2], ?_⟩
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    by_cases hL : T (-B)
    · by_cases hR : T B
      · by_contra hlt
        exact (r3 hR).1 ((l3 hL).2 _ (by omega))
      · rw [r4 hR]; exact l2
    · rw [l4 hL]; exact r1
  · intro u
    simp only [Bool.false_eq_true, ite_false, ite_true]
    constructor
    · intro hu
      by_contra! hcon
      obtain ⟨c1, c2⟩ := hcon
      -- `u` lies strictly between two cells of the complement
      have hp : ∃ p < u, ¬ T p := by
        by_cases hL : T (-B)
        · have h1 := c1 hL
          have h2 : l ≠ u := fun e => (l3 hL).1 (e ▸ hu)
          exact ⟨l, by omega, (l3 hL).1⟩
        · refine ⟨-B, ?_, hL⟩
          by_contra h1
          exact hL ((low u (by omega)).1 hu)
      have hq : ∃ q > u, ¬ T q := by
        by_cases hR : T B
        · have h1 := c2 hR
          have h2 : r - 1 ≠ u := fun e => (r3 hR).1 (e ▸ hu)
          exact ⟨r - 1, by omega, (r3 hR).1⟩
        · refine ⟨B, ?_, hR⟩
          by_contra h1
          exact hR ((high u (by omega)).1 hu)
      obtain ⟨p, hpu, hp⟩ := hp
      obtain ⟨q, hqu, hq⟩ := hq
      exact conv p u q hp hq hpu hqu hu
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact (l3 h1).2 u h2
      · exact (r3 h1).2 u h2

/-- Distance from the edge `a`, to the right (`s = true`) or to the left (`s = false`). It is
nonnegative exactly on that side of the edge. -/
def dist (s : Bool) (a u : ℤ) : ℤ := if s then u - a else a - 1 - u

/-- Position of an interval of length `n` that begins at distance `X` from the edge `a`. -/
def place (s : Bool) (a X : ℤ) (n : ℕ) : ℤ := if s then a + X else a - X - n

theorem place_iff (s : Bool) (a X u : ℤ) (n : ℕ) :
    (place s a X n ≤ u ∧ u < place s a X n + n) ↔ (X ≤ dist s a u ∧ dist s a u < X + n) := by
  cases s <;> simp [place, dist] <;> omega

/-- The coordinate `B` or `-B`. -/
def far (B : ℕ) (s : Bool) : ℤ := if s then B else -B

theorem dist_far_mono {s : Bool} {B : ℕ} {a u : ℤ} (ha : -(B : ℤ) ≤ a ∧ a ≤ B)
    (h : 0 ≤ dist s (far B s) u) : 0 ≤ dist s a u := by
  cases s <;> simp only [dist, far, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> omega

theorem near_of_not_far {B : ℕ} {u : ℤ} (h : ¬ ∃ s, 0 ≤ dist s (far B s) u) :
    -(B : ℤ) ≤ u ∧ u ≤ B := by
  simp only [Bool.exists_bool, dist, far, Bool.false_eq_true, ite_false, ite_true] at h
  omega

/-- A cell of a quarter-plane outside its corner square of side `p ≥ 2 B` lies outside the box. -/
theorem far_of_beyond {s r : Bool} {B : ℕ} {a b u v p : ℤ} (hp : 2 * (B : ℤ) ≤ p)
    (ha : -(B : ℤ) ≤ a ∧ a ≤ B) (hb : -(B : ℤ) ≤ b ∧ b ≤ B) (hu : 0 ≤ dist s a u)
    (hv : 0 ≤ dist r b v) (h : ¬ (dist s a u < p ∧ dist r b v < p)) :
    0 ≤ dist s (far B s) u ∨ 0 ≤ dist r (far B r) v := by
  cases s <;> cases r <;>
    simp only [dist, far, Bool.false_eq_true, ite_false, ite_true] at hu hv h ⊢ <;> omega

theorem abs_le_of_dist {s : Bool} {B : ℕ} {a u p : ℤ} (ha : -(B : ℤ) ≤ a ∧ a ≤ B)
    (hu : 0 ≤ dist s a u) (h : dist s a u < p) : -(B + p) ≤ u ∧ u ≤ B + p := by
  cases s <;> simp only [dist, Bool.false_eq_true, ite_false, ite_true] at hu h <;> omega

/-- The two sides of a coordinate are disjoint if the left edge is not right of the right one. -/
theorem dist_side_unique {l : Bool → ℤ} (hl : l false ≤ l true) {s s' : Bool} {u : ℤ}
    (h : 0 ≤ dist s (l s) u) (h' : 0 ≤ dist s' (l s') u) : s = s' := by
  cases s <;> cases s' <;> first
    | rfl
    | (exfalso
       simp only [dist, Bool.false_eq_true, ite_false, ite_true] at h h'
       omega)

/-- A coordinate outside the box determines its side. -/
theorem side_of_far {s s' : Bool} {B : ℕ} {a u : ℤ} (ha : -(B : ℤ) ≤ a ∧ a ≤ B)
    (h : 0 ≤ dist s (far B s) u) (h' : 0 ≤ dist s' a u) : s = s' := by
  cases s <;> cases s' <;> first
    | rfl
    | (exfalso
       simp only [dist, far, Bool.false_eq_true, ite_false, ite_true] at h h'
       omega)

/-- Outside a box, a region without half-strip ends consists of the quarter-planes `(s, t)`
with `R (far B s) (far B t)`. The one with horizontal direction `s` and vertical direction
`t` has its corner at `(a t s, b s t)`. -/
theorem exists_corners {R : ℤ → ℤ → Prop} {B : ℕ} (hR : EdgesWithin B R)
    (hno : ¬ HasHalfStrip R) : ∃ a b : Bool → Bool → ℤ,
      (∀ s t, (-(B : ℤ) ≤ a s t ∧ a s t ≤ B) ∧ (-(B : ℤ) ≤ b s t ∧ b s t ≤ B)) ∧
      (∀ s, a s false ≤ a s true ∧ b s false ≤ b s true) ∧
      (∀ t u v, 0 ≤ dist t (far B t) v →
        (R u v ↔ ∃ s, R (far B s) (far B t) ∧ 0 ≤ dist s (a t s) u)) ∧
      (∀ s u v, 0 ≤ dist s (far B s) u →
        (R u v ↔ ∃ t, R (far B s) (far B t) ∧ 0 ≤ dist t (b s t) v)) := by
  have cl (s : Bool) (u : ℤ) (h : 0 ≤ dist s (far B s) u) : clamp B u = far B s := by
    cases s <;> simp [dist, far, clamp] at * <;> omega
  have cc (u : ℤ) : clamp B (clamp B u) = clamp B u := by unfold clamp; omega
  have cf (s : Bool) : clamp B (far B s) = far B s := by cases s <;> simp [clamp, far]
  have row (t : Bool) (u v : ℤ) (h : 0 ≤ dist t (far B t) v) : R u v ↔ R u (far B t) := by
    rw [hR u v, hR u (far B t), cl t v h, cf]
  have col (s : Bool) (u v : ℤ) (h : 0 ≤ dist s (far B s) u) : R u v ↔ R (far B s) v := by
    rw [hR u v, hR (far B s) v, cl s u h, cf]
  have h1 (t : Bool) := rays (T := fun u => R u (far B t)) (B := B)
    (fun u => by rw [hR u, hR (clamp B u)]; simp only [cc, cf]) (fun p q hpq => hno ⟨p, q, by
      cases t
      · refine ⟨-B - 1, Or.inr (Or.inl fun v hv => ?_)⟩
        have e (u : ℤ) : R u v ↔ R u (far B false) := row false u v (by simp [dist, far]; omega)
        simpa only [IsRun, e] using hpq
      · refine ⟨B, Or.inl fun v hv => ?_⟩
        have e (u : ℤ) : R u v ↔ R u (far B true) := row true u v (by simp [dist, far]; omega)
        simpa only [IsRun, e] using hpq⟩)
  have h2 (s : Bool) := rays (T := fun v => R (far B s) v) (B := B)
    (fun v => by rw [hR _ v, hR _ (clamp B v)]; simp only [cc, cf]) (fun p q hpq => hno ⟨p, q, by
      cases s
      · refine ⟨-B - 1, Or.inr (Or.inr (Or.inr fun u hu => ?_))⟩
        have e (v : ℤ) : R u v ↔ R (far B false) v := col false u v (by simp [dist, far]; omega)
        simpa only [IsRun, e] using hpq
      · refine ⟨B, Or.inr (Or.inr (Or.inl fun u hu => ?_))⟩
        have e (v : ℤ) : R u v ↔ R (far B true) v := col true u v (by simp [dist, far]; omega)
        simpa only [IsRun, e] using hpq⟩)
  choose a a1 a2 a3 using h1
  choose b b1 b2 b3 using h2
  refine ⟨a, b, fun s t => ⟨a2 s t, b2 s t⟩, fun s => ⟨a1 s, b1 s⟩, ?_, ?_⟩
  · intro t u v h
    rw [row t u v h, a3 t u]
    simp only [Bool.exists_bool, dist, far, Bool.false_eq_true, ite_false, ite_true]
    refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_) <;> omega
  · intro s u v h
    rw [col s u v h, b3 s v]
    simp only [Bool.exists_bool, dist, far, Bool.false_eq_true, ite_false, ite_true]
    refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_) <;> omega

/-- **Theorem D, construction.** An infinite region with finitely many edges and without
half-strip end, scaled by any large `c`, is tiled by one square of each side `1, 2, 3, …`. -/
theorem tile_region {R : ℤ → ℤ → Prop} {B : ℕ} (hR : EdgesWithin B R)
    (hinf : {p : ℤ × ℤ | R p.1 p.2}.Infinite) (hno : ¬ HasHalfStrip R) :
    ∃ C : ℕ, ∀ c ≥ C, ∃ x y : ℕ → ℤ, ∀ u v,
      (R (u / c) (v / c) → ∃! n, 1 ≤ n ∧ Contains (x n) (y n) n u v) ∧
      ∀ n, 1 ≤ n → Contains (x n) (y n) n u v → R (u / c) (v / c) := by
  classical
  obtain ⟨a, b, hab, hord, hrow, hcol⟩ := exists_corners hR hno
  -- the corner squares of side `2 ^ t` contain the part of the quarter-planes in the box
  let t : ℕ := 2 * B
  have ht : 2 * (B : ℤ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := 2 * B)).le
  let Q (s r : Bool) : Prop := R (far B s) (far B r)
  let U (s r : Bool) (u : ℤ) : ℤ := dist s (a r s) u
  let V (s r : Bool) (v : ℤ) : ℤ := dist r (b s r) v
  let Beyond (s r : Bool) (u v : ℤ) : Prop :=
    0 ≤ U s r u ∧ 0 ≤ V s r v ∧ ¬ (U s r u < 2 ^ t ∧ V s r v < 2 ^ t)
  have out (s r : Bool) (u v : ℤ) (h : Beyond s r u v) :
      0 ≤ dist s (far B s) u ∨ 0 ≤ dist r (far B r) v :=
    far_of_beyond ht (hab r s).1 (hab s r).2 h.1 h.2.1 h.2.2
  have beyond_mem (s r : Bool) (u v : ℤ) (hq : Q s r) (h : Beyond s r u v) : R u v := by
    rcases out s r u v h with h1 | h1
    · exact (hcol s u v h1).2 ⟨r, hq, h.2.1⟩
    · exact (hrow r u v h1).2 ⟨s, hq, h.1⟩
  have beyond_unique (s r s' r' : Bool) (u v : ℤ) (h : Beyond s r u v) (h' : Beyond s' r' u v) :
      s = s' ∧ r = r' := by
    rcases out s r u v h with h1 | h1
    · obtain rfl : s = s' := side_of_far (hab r' s').1 h1 h'.1
      exact ⟨rfl, dist_side_unique (hord s).2 h.2.1 h'.2.1⟩
    · obtain rfl : r = r' := side_of_far (hab s' r').2 h1 h'.2.1
      exact ⟨dist_side_unique (hord r).1 h.1 h'.1, rfl⟩
  -- the cells that are left over
  let E : Set (ℤ × ℤ) := {p | R p.1 p.2 ∧ ∀ s r, Q s r → ¬ Beyond s r p.1 p.2}
  have hE : E.Finite := by
    let m : ℤ := B + 2 ^ t
    refine (Set.finite_Icc ((-m, -m) : ℤ × ℤ) (m, m)).subset ?_
    rintro ⟨u, v⟩ ⟨hp, hb⟩
    have small (s r : Bool) (hq : Q s r) (h1 : 0 ≤ U s r u) (h2 : 0 ≤ V s r v) :
        (-m ≤ u ∧ u ≤ m) ∧ -m ≤ v ∧ v ≤ m := by
      have h3 := not_not.mp fun h => hb s r hq ⟨h1, h2, h⟩
      exact ⟨abs_le_of_dist (hab r s).1 h1 h3.1, abs_le_of_dist (hab s r).2 h2 h3.2⟩
    have hbox : (-m ≤ u ∧ u ≤ m) ∧ -m ≤ v ∧ v ≤ m := by
      by_cases h1 : ∃ s, 0 ≤ dist s (far B s) u
      · obtain ⟨s, hs⟩ := h1
        obtain ⟨r, hq, hr⟩ := (hcol s u v hs).1 hp
        exact small s r hq (dist_far_mono (hab r s).1 hs) hr
      · by_cases h2 : ∃ r, 0 ≤ dist r (far B r) v
        · obtain ⟨r, hr⟩ := h2
          obtain ⟨s, hq, hs⟩ := (hrow r u v hr).1 hp
          exact small s r hq hs (dist_far_mono (hab s r).2 hr)
        · have h3 := near_of_not_far h1
          have h4 := near_of_not_far h2
          simp only [m]
          omega
    exact ⟨⟨hbox.1.1, hbox.2.1⟩, hbox.1.2, hbox.2.2⟩
  have hquad : ∃ s r, Q s r := by
    by_contra! h
    exact hinf (hE.subset fun p hp => ⟨hp, fun s r hq => absurd hq (h s r)⟩)
  have : Fintype E := hE.fintype
  let K : ℕ := 12 + Fintype.card E
  obtain ⟨C, hC⟩ := build K (fun _ => 1) 0 (fun N _ => by simp; positivity)
  refine ⟨C, fun c hc => ?_⟩
  -- the plan: leftover cells on level 0, three squares per quarter-plane from level `t` on
  let κ (j : ℕ) : Type := {i : (Bool × Bool) × Fin 3 // t ≤ j ∧ Q i.1.1 i.1.2} ⊕ {_e : E // j = 0}
  let X (p : Σ j, κ j) : ℤ := Sum.elim (fun i => place i.val.1.1 (a i.val.1.2 i.val.1.1)
    ((2 ^ p.1 * dx i.val.2 : ℕ) : ℤ) (2 ^ p.1)) (fun e => e.val.val.1) p.2
  let Y (p : Σ j, κ j) : ℤ := Sum.elim (fun i => place i.val.1.2 (b i.val.1.1 i.val.1.2)
    ((2 ^ p.1 * dy i.val.2 : ℕ) : ℤ) (2 ^ p.1)) (fun e => e.val.val.2) p.2
  have quad_iff (j : ℕ) (i : {i : (Bool × Bool) × Fin 3 // t ≤ j ∧ Q i.1.1 i.1.2}) (u v : ℤ) :
      Contains (X ⟨j, Sum.inl i⟩) (Y ⟨j, Sum.inl i⟩) (2 ^ j) u v ↔
        InRing j i.val.2 (U i.val.1.1 i.val.1.2 u) (V i.val.1.1 i.val.1.2 v) :=
    and_congr (place_iff _ _ _ _ _) (place_iff _ _ _ _ _)
  have cell_iff (j : ℕ) (e : {_e : E // j = 0}) (u v : ℤ) :
      Contains (X ⟨j, Sum.inr e⟩) (Y ⟨j, Sum.inr e⟩) (2 ^ j) u v ↔ e.val.val = (u, v) := by
    obtain ⟨⟨⟨p, q⟩, he⟩, rfl⟩ := e
    simp only [Contains, X, Y, Sum.elim_inr, Prod.mk.injEq]
    omega
  have beyond_of (j : ℕ) (hj : t ≤ j) (e : Fin 3) (s r : Bool) (u v : ℤ)
      (h : InRing j e (U s r u) (V s r v)) : Beyond s r u v := by
    have h1 := h.bounds
    have h2 : (2 : ℤ) ^ t ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
    exact ⟨h1.1, h1.2.1, by omega⟩
  obtain ⟨k, x, y, h⟩ := hC c hc κ X Y (fun _ => ()) t
    (fun j => by
      have h1 : Fintype.card {i : (Bool × Bool) × Fin 3 // t ≤ j ∧ Q i.1.1 i.1.2} ≤ 12 :=
        (Fintype.card_subtype_le _).trans (by simp)
      have h2 : Fintype.card {_e : E // j = 0} ≤ Fintype.card E := Fintype.card_subtype_le _
      have h3 : Fintype.card (κ j) ≤ K := by
        rw [Fintype.card_sum]; exact Nat.add_le_add h1 h2
      exact h3.trans (Nat.le_mul_of_pos_right _ (by omega)))
    (fun j hj => by
      obtain ⟨s, r, hq⟩ := hquad
      exact ⟨Sum.inl ⟨((s, r), 0), hj, hq⟩⟩) (by
      rintro ⟨j, i | e⟩ ⟨j', i' | e'⟩ u v - hp hp'
      · have h1 := (quad_iff j i u v).1 hp
        have h2 := (quad_iff j' i' u v).1 hp'
        obtain ⟨⟨⟨s, r⟩, e⟩, hj, hq⟩ := i
        obtain ⟨⟨⟨s', r'⟩, e'⟩, hj', hq'⟩ := i'
        obtain ⟨rfl, rfl⟩ := beyond_unique s r s' r' u v (beyond_of j hj e s r u v h1)
          (beyond_of j' hj' e' s' r' u v h2)
        obtain ⟨rfl, rfl⟩ := InRing.unique h1 h2
        rfl
      · have h1 := beyond_of j i.2.1 _ _ _ u v ((quad_iff j i u v).1 hp)
        have h2 := e'.val.property.2 _ _ i.2.2
        rw [(cell_iff j' e' u v).1 hp'] at h2
        exact absurd h1 h2
      · have h1 := beyond_of j' i'.2.1 _ _ _ u v ((quad_iff j' i' u v).1 hp')
        have h2 := e.val.property.2 _ _ i'.2.2
        rw [(cell_iff j e u v).1 hp] at h2
        exact absurd h1 h2
      · have h1 := (cell_iff j e u v).1 hp
        have h2 := (cell_iff j' e' u v).1 hp'
        obtain ⟨e, rfl⟩ := e
        obtain ⟨e', rfl⟩ := e'
        obtain rfl : e = e' := Subtype.ext (h1.trans h2.symm)
        rfl)
  have copy (q : ℕ × ℕ) : IsCopy (fun _ => 1) q ↔ 1 ≤ q.1 ∧ q.2 = 0 := by
    have h1 : (q.2 : ℕ∞) < 1 ↔ q.2 = 0 := by
      rw [← Nat.cast_one, Nat.cast_lt]
      exact Nat.lt_one_iff
    exact and_congr_right fun _ => h1
  refine ⟨fun n => x (n, 0), fun n => y (n, 0), fun u v => ⟨fun huv => ?_, fun n hn hcn => ?_⟩⟩
  · have ex : ∃ p, () = () ∧ Contains (X p) (Y p) (2 ^ p.1) (u / c) (v / c) := by
      by_cases hb : ∃ s r, Q s r ∧ Beyond s r (u / c) (v / c)
      · obtain ⟨s, r, hq, h1, h2, h3⟩ := hb
        obtain ⟨j, hj, e, he⟩ := exists_inRing t h1 h2 h3
        exact ⟨⟨j, Sum.inl ⟨((s, r), e), hj, hq⟩⟩, rfl, (quad_iff j _ _ _).2 he⟩
      · push Not at hb
        exact ⟨⟨0, Sum.inr ⟨⟨(u / c, v / c), huv, hb⟩, rfl⟩⟩, rfl, (cell_iff 0 _ _ _).2 rfl⟩
    obtain ⟨⟨n, i⟩, ⟨hq, -, hcov⟩, huniq⟩ := (h () u v).1 ex
    obtain ⟨hn, rfl : i = 0⟩ := (copy _).1 hq
    refine ⟨n, ⟨hn, hcov⟩, fun m hm => ?_⟩
    exact congrArg Prod.fst (huniq (m, 0) ⟨(copy _).2 ⟨hm.1, rfl⟩, rfl, hm.2⟩)
  · obtain ⟨⟨j, i | e⟩, -, hp⟩ := (h () u v).2 (n, 0) ((copy _).2 ⟨hn, rfl⟩) rfl hcn
    · exact beyond_mem _ _ _ _ i.2.2 (beyond_of j i.2.1 _ _ _ _ _ ((quad_iff j i _ _).1 hp))
    · have h1 := e.val.property.1
      rwa [(cell_iff j e _ _).1 hp] at h1

end MoreTilings
