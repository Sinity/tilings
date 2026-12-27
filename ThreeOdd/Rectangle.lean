module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three odd squares in a rectangle

`Rect.Real a b c`: some rectangle is tiled by different squares whose odd sides are exactly
`a, b, c`. `geometry`: this holds if and only if two rectangles, of sizes `(b-a)/2 × (c+a)/2` and
`(c-a)/2 × (b+a)/2`, can be tiled with no side used twice. `lower` and `upper` count the triples for
which it fails.
-/

namespace Rect
open Finset
noncomputable section
open scoped Classical
set_option maxRecDepth 4096

def Valid (a b c : ℕ) : Prop :=
  a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ a < b ∧ b < c

abbrev Realization := ℕ → ℕ → ℕ → Prop

def Necessary (R : Realization) :=
  ∀ a b c, Valid a b c → R a b c → 2*c ≤ (b-a)^2

def Sufficient (R : Realization) (D : ℕ) :=
  ∀ a b c, Valid a b c → D*c ≤ (b-a)^2 → R a b c

/-- Triples stored as (maximum, smallest, middle). -/
def bad (R : Realization) (N : ℕ) (C : Finset ℕ) :=
  (C ×ˢ range N ×ˢ range N).filter fun p =>
    Valid p.2.1 p.2.2 p.1 ∧ ¬ R p.2.1 p.2.2 p.1

theorem mem_bad {R N C} {p : ℕ × ℕ × ℕ} :
    p ∈ bad R N C ↔ (p.1 ∈ C ∧ p.2.1 < N ∧ p.2.2 < N) ∧
      Valid p.2.1 p.2.2 p.1 ∧ ¬ R p.2.1 p.2.2 p.1 := by
  simp only [bad,mem_filter,mem_product,mem_range]

theorem upper {R : Realization} {D N : ℕ} (h : Sufficient R D)
    (C : Finset ℕ) (hC : ∀ c ∈ C, c ≤ N) :
    #(bad R N C) ≤ #C * (N * (D * (N.sqrt+1))) := by
  let code : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun ⟨c,a,b⟩ => (c,a,b-a)
  suffices #(bad R N C) ≤ #(C ×ˢ range N ×ˢ range (D * (N.sqrt+1))) by
    simpa using this
  apply card_le_card_of_injOn code
  · rintro ⟨c,a,b⟩ hp
    simp only [bad, mem_coe, mem_filter, mem_product, mem_range, code] at hp ⊢
    obtain ⟨⟨hc,ha,_⟩,hv,hn⟩ := hp
    refine ⟨hc,ha,?_⟩
    have hg : (b-a)^2 < D*N :=
      lt_of_lt_of_le (lt_of_not_ge fun e => hn (h a b c hv e)) (Nat.mul_le_mul_left D (hC c hc))
    have ht : D*N ≤ (D * (N.sqrt+1))^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul (by simpa [sq] using Nat.le_mul_self D) (Nat.lt_succ_sqrt' N).le
    exact lt_of_not_ge fun e => (hg.trans_le ht).not_ge (Nat.pow_le_pow_left e 2)
  · rintro ⟨c,a,b⟩ hp ⟨d,x,y⟩ hq he
    simp only [mem_coe, mem_bad, Valid, code, Prod.mk.injEq] at hp hq he ⊢
    omega

theorem lower {R : Realization} {N : ℕ} (h : Necessary R)
    (C : Finset ℕ) (hC : ∀ c ∈ C, N < 2*c ∧ c % 2 = 1) :
    #C * (N / 16 * (N.sqrt / 4)) ≤ #(bad R N C) := by
  let code : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun ⟨c,i,j⟩ => (c,2*i+1,2*i+1+2*(j+1))
  suffices #(C ×ˢ range (N/16) ×ˢ range (N.sqrt/4)) ≤ #(bad R N C) by
    simpa using this
  apply card_le_card_of_injOn code
  · rintro ⟨c,i,j⟩ hp
    simp only [mem_coe, mem_product, mem_range] at hp
    obtain ⟨hc,hi,hj⟩ := hp
    obtain ⟨hc',ho⟩ := hC c hc
    have hs := Nat.sqrt_le_self N
    have hs' : 4*N.sqrt ≤ N := by
      exact le_trans (Nat.mul_le_mul_right _ (show 4 ≤ N.sqrt by omega)) (Nat.sqrt_le N)
    simp only [code, mem_coe, mem_bad, Valid]
    refine ⟨⟨hc,by omega,by omega⟩,by omega,fun hr => ?_⟩
    have hf := h _ _ _ (by unfold Valid; omega) hr
    have hg := Nat.pow_le_pow_left
      (show 2*i+1+2*(j+1)-(2*i+1) ≤ N.sqrt by omega) 2
    exact (not_le_of_gt hc') (hf.trans (hg.trans (Nat.sqrt_le' N)))
  · rintro ⟨c,i,j⟩ _ ⟨d,x,y⟩ _ he
    simp only [code, Prod.mk.injEq] at he ⊢
    omega

theorem slice {R : Realization} {D : ℕ} (hn : Necessary R) (hs : Sufficient R D)
    {c : ℕ} (ho : c % 2 = 1) :
    c / 16 * (c.sqrt / 4) ≤ #(bad R c {c}) ∧
    #(bad R c {c}) ≤ c * (D * (c.sqrt+1)) := by
  constructor
  · simpa using lower (N := c) hn {c} (by simp; omega)
  · simpa using upper (N := c) hs {c} (by simp)

theorem throughLower {R : Realization} (hn : Necessary R) (N : ℕ) :
    N / 8 * (N / 16 * (N.sqrt / 4)) ≤ #(bad R N (range (N+1))) := by
  let f := fun i : ℕ => 2*(N/4+i+1)+1
  let C := (range (N/8)).image f
  have hc : #C = N/8 := by
    unfold C
    rw [card_image_of_injective _ (show Function.Injective f by
      intro i j he; unfold f at he; omega), card_range]
  have sub : C ⊆ range (N+1) := by
    intro c h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    simp only [mem_range, f] at hi ⊢
    omega
  have hl := lower (N := N) hn C (by
    intro c h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    unfold f
    omega)
  rw [hc] at hl
  refine hl.trans (card_le_card ?_)
  intro p hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp (mem_filter.mp hp).1).1,
    (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩


-- Same definition as in Check/OneSquare.lean (OneSquareOfEachSize.Tiles).
def Tiles (w h : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x y : ℕ → ℕ, (∀ n ∈ S, 1 ≤ n ∧ x n + n ≤ w ∧ y n + n ≤ h) ∧
    ∀ u v, u < w → v < h → ∃! n, n ∈ S ∧ x n ≤ u ∧ u < x n + n ∧ y n ≤ v ∧ v < y n + n

theorem capacity {k t : ℕ} {S : Finset ℕ} (ht : Tiles k t S) :
    6 * (k*t) ≤ k*(k+1)*(2*k+1) := by
  obtain ⟨x,y,hb,hc⟩ := ht
  let cells := fun n => (range n ×ˢ range n).image
    (fun p => (x n + p.1, y n + p.2))
  have sub : range k ×ˢ range t ⊆ S.biUnion cells := by
    rintro ⟨u,v⟩ hp
    simp only [mem_product, mem_range] at hp
    obtain ⟨n,⟨hn,hx,hx',hy,hy'⟩,_⟩ := hc u v hp.1 hp.2
    exact mem_biUnion.mpr ⟨n,hn,mem_image.mpr ⟨(u-x n,v-y n),
      by simp only [mem_product, mem_range]; omega, by simp only [Prod.mk.injEq]; omega⟩⟩
  have bound : k*t ≤ ∑ n ∈ range (k+1), n^2 := calc
    _ = #(range k ×ˢ range t) := by simp
    _ ≤ #(S.biUnion cells) := card_le_card sub
    _ ≤ ∑ n ∈ S, #(cells n) := card_biUnion_le
    _ ≤ ∑ n ∈ S, n^2 := sum_le_sum fun n _ => by
      simpa only [card_product, card_range, sq] using
        (card_image_le (s := range n ×ˢ range n) (f := fun p => (x n+p.1,y n+p.2)))
    _ ≤ _ := sum_le_sum_of_subset (by
      intro n hn
      have := hb n hn
      rw [mem_range]
      omega)
  have formula (m : ℕ) : 6 * (∑ n ∈ range (m+1), n^2) = m*(m+1)*(2*m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih]
      ring
  rw [← formula]
  exact Nat.mul_le_mul_left 6 bound

def Pair (w h u v : ℕ) :=
  ∃ S T, Tiles w h S ∧ Tiles u v T ∧ Disjoint S T

def Gaps (a b c : ℕ) :=
  Pair ((b-a)/2) ((c+a)/2) ((c-a)/2) ((b+a)/2)

theorem obstruction {a b c : ℕ} (hv : Valid a b c) (hg : Gaps a b c) :
    3*(c+a) ≤ ((b-a)/2+1)*(2*((b-a)/2)+1) := by
  obtain ⟨S,T,ht,_,_⟩ := hg
  unfold Valid at hv
  let k := (b-a)/2
  have hk : 0 < k := by unfold k; omega
  have he : c+a = 2*((c+a)/2) := by omega
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    k*(3*(c+a)) = 6*(k*((c+a)/2)) := by
      conv => lhs; rw [he]
      ring
    _ ≤ k*(k+1)*(2*k+1) := capacity ht
    _ = _ := by unfold k; ring

theorem necessary : Necessary Gaps := by
  intro a b c hv hg
  have hh := obstruction hv hg
  unfold Valid at hv
  have he : b-a = 2*((b-a)/2) := by omega
  have hk : 1 ≤ (b-a)/2 := by omega
  have h : ((b-a)/2+1)*(2*((b-a)/2)+1) ≤ 6*((b-a)/2)^2 :=
    le_trans (Nat.mul_le_mul (show (b-a)/2+1 ≤ 2*((b-a)/2) by omega)
      (show 2*((b-a)/2)+1 ≤ 3*((b-a)/2) by omega)) (by apply le_of_eq; ring)
  rw [he]
  nlinarith

def Fits (s E w h : ℕ) :=
  s ≤ min w h ∧ E * max w h ≤ (min w h)^2

/-- Uniform two-box input in integer units, epsilon = 1/E. -/
def Filling (s E : ℕ) :=
  ∀ w h u v, Fits s E w h → Fits s E u v → Pair w h u v

def constant (s E : ℕ) := 4*(s^2+E+1)

theorem sufficient {s E : ℕ} (fill : Filling s E) : Sufficient Gaps (constant s E) := by
  intro a b c hv hg
  unfold Valid at hv
  unfold constant at hg
  let k := (b-a)/2
  have he : b-a = 2*k := by unfold k; omega
  rw [he] at hg
  have hk : (s^2+E+1)*c ≤ k^2 := by nlinarith
  have hs : s ≤ k := by
    have hu := Nat.mul_le_mul_left (s^2+E+1) (show 1 ≤ c by omega)
    by_contra! h
    have := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
    omega
  have he' : E*c ≤ k^2 :=
    le_trans (Nat.mul_le_mul_right c (show E ≤ s^2+E+1 by omega)) hk
  have fit (w t : ℕ) (hw : k ≤ w) (ht : k ≤ t) (hw' : w ≤ c) (ht' : t ≤ c) :
      Fits s E w t := by
    have hm := le_min hw ht
    exact ⟨hs.trans hm, (Nat.mul_le_mul_left E (max_le hw' ht')).trans
      (he'.trans (Nat.pow_le_pow_left hm 2))⟩
  apply fill <;> apply fit <;> omega


abbrev Region := ℕ → ℕ → Prop

def Box (x y w h : ℕ) : Region := fun u v =>
  x ≤ u ∧ u < x+w ∧ y ≤ v ∧ v < y+h

def Hit (x y : ℕ → ℕ) (n : ℕ) := Box (x n) (y n) n n

structure Cover (R : Region) (S : Finset ℕ) (x y : ℕ → ℕ) : Prop where
  pos : ∀ n ∈ S, 0 < n
  inside : ∀ n ∈ S, ∀ u v, Hit x y n u v → R u v
  unique : ∀ u v, R u v → ∃! n, n ∈ S ∧ Hit x y n u v

def Paves (R : Region) (S : Finset ℕ) := ∃ x y, Cover R S x y

theorem corners {R S x y} (h : Cover R S x y) {n : ℕ} (hn : n ∈ S) :
    R (x n) (y n) ∧ R (x n+n-1) (y n+n-1) := by
  have := h.pos n hn
  constructor <;> apply h.inside n hn <;> unfold Hit Box <;> omega

theorem origin {w t S} : Tiles w t S ↔ Paves (Box 0 0 w t) S := by
  constructor
  · rintro ⟨x,y,hb,hc⟩
    refine ⟨x,y,fun n hn => (hb n hn).1,?_,?_⟩
    · intro n hn u v hh
      have := hb n hn
      unfold Hit Box at *
      omega
    · intro u v huv
      unfold Box at huv
      exact hc u v (by omega) (by omega)
  · rintro ⟨x,y,h⟩
    refine ⟨x,y,?_,?_⟩
    · intro n hn
      have := (corners h hn).2
      have := h.pos n hn
      unfold Box at *
      omega
    · intro u v hu hv
      exact h.unique u v (by unfold Box; omega)

/-- A local even grid, anchored at (l,d). The sampled start is a ceiling. -/
theorem halve {l d w t S} (p : Paves (Box l d (2*w) (2*t)) S)
    (even : ∀ n ∈ S, n%2 = 0) : Tiles w t (S.image (· / 2)) := by
  obtain ⟨x,y,h⟩ := p
  let X := fun m => (x (2*m)+1-l)/2
  let Y := fun m => (y (2*m)+1-d)/2
  have key (n u v : ℕ) (hn : n ∈ S) :
      Hit X Y (n/2) u v ↔ Hit x y n (l+2*u) (d+2*v) := by
    have := even n hn
    have he : 2*(n/2) = n := by omega
    have hb := (corners h hn).1
    unfold Box at hb
    unfold Hit Box X Y
    rw [he]
    omega
  apply origin.mpr
  refine ⟨X,Y,?_,?_,?_⟩
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    have := even n hn
    have := h.pos n hn
    omega
  · intro m hm u v hh
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    have := h.inside n hn _ _ ((key n u v hn).mp hh)
    unfold Box at *
    omega
  · intro u v huv
    unfold Box at huv
    obtain ⟨n,⟨hn,hh⟩,hu⟩ := h.unique (l+2*u) (d+2*v) (by unfold Box; omega)
    refine ⟨n/2,⟨mem_image_of_mem _ hn,(key n u v hn).mpr hh⟩,?_⟩
    rintro m ⟨hm,hk⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    rw [hu j ⟨hj,(key j u v hj).mp hk⟩]

theorem doubleBox {w t S} (p : Tiles w t S) (l d : ℕ) :
    Paves (Box l d (2*w) (2*t)) (S.image (2*·)) := by
  obtain ⟨x,y,h⟩ := origin.mp p
  let X := fun m => l+2*x (m/2)
  let Y := fun m => d+2*y (m/2)
  have key (n u v : ℕ) (hu : l ≤ u) (hv : d ≤ v) :
      Hit X Y (2*n) u v ↔ Hit x y n ((u-l)/2) ((v-d)/2) := by
    unfold Hit Box X Y
    rw [show 2*n/2 = n by omega]
    omega
  refine ⟨X,Y,?_,?_,?_⟩
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    have := h.pos n hn
    omega
  · intro m hm u v hh
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    have hu : l ≤ u := by unfold Hit Box X at hh; omega
    have hv : d ≤ v := by unfold Hit Box Y at hh; omega
    have := h.inside n hn _ _ ((key n u v hu hv).mp hh)
    unfold Box at *
    omega
  · intro u v huv
    unfold Box at huv
    obtain ⟨n,⟨hn,hh⟩,hu⟩ := h.unique ((u-l)/2) ((v-d)/2) (by unfold Box; omega)
    have k := fun n => key n u v huv.1 huv.2.2.1
    refine ⟨2*n,⟨mem_image_of_mem _ hn,(k n).mpr hh⟩,?_⟩
    rintro m ⟨hm,hk⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    rw [hu j ⟨hj,(k j).mp hk⟩]


def join (L R : Region) : Region := fun u v => L u v ∨ R u v

theorem glue {L R S T} (p : Paves L S) (q : Paves R T) (dis : Disjoint S T)
    (sep : ∀ u v, L u v → ¬ R u v) : Paves (join L R) (S ∪ T) := by
  obtain ⟨x,y,h⟩ := p
  obtain ⟨z,w,g⟩ := q
  let X := fun n => if n ∈ S then x n else z n
  let Y := fun n => if n ∈ S then y n else w n
  have left (n) (hn : n ∈ S) : Hit X Y n = Hit x y n := by simp [Hit,X,Y,hn]
  have right (n) (hn : n ∈ T) : Hit X Y n = Hit z w n := by
    have hh : n ∉ S := fun hs => disjoint_left.mp dis hs hn
    simp [Hit,X,Y,hh]
  refine ⟨X,Y,?_,?_,?_⟩
  · intro n hn
    exact (mem_union.mp hn).elim (h.pos n) (g.pos n)
  · intro n hn u v hh
    rcases mem_union.mp hn with hs|ht
    · rw [left n hs] at hh
      exact Or.inl (h.inside n hs u v hh)
    · rw [right n ht] at hh
      exact Or.inr (g.inside n ht u v hh)
  · rintro u v (hl|hr)
    · obtain ⟨n,⟨hn,hh⟩,hu⟩ := h.unique u v hl
      refine ⟨n,⟨mem_union_left _ hn,by rw [left n hn]; exact hh⟩,?_⟩
      rintro m ⟨hm,hk⟩
      rcases mem_union.mp hm with hs|ht
      · rw [left m hs] at hk
        exact hu m ⟨hs,hk⟩
      · rw [right m ht] at hk
        exact (sep u v hl (g.inside m ht u v hk)).elim
    · obtain ⟨n,⟨hn,hh⟩,hu⟩ := g.unique u v hr
      refine ⟨n,⟨mem_union_right _ hn,by rw [right n hn]; exact hh⟩,?_⟩
      rintro m ⟨hm,hk⟩
      rcases mem_union.mp hm with hs|ht
      · rw [left m hs] at hk
        exact (sep u v (h.inside m hs u v hk) hr).elim
      · rw [right m ht] at hk
        exact hu m ⟨ht,hk⟩

theorem restrict {R S x y} (h : Cover R S x y) (L : Region) (P : ℕ → Prop) [DecidablePred P]
    (sub : ∀ u v, L u v → R u v)
    (key : ∀ n ∈ S, ∀ u v, Hit x y n u v → (L u v ↔ P n)) :
    Paves L (S.filter P) := by
  refine ⟨x,y,fun n hn => h.pos n (mem_filter.mp hn).1,?_,?_⟩
  · intro n hn u v hh
    obtain ⟨hs,hp⟩ := mem_filter.mp hn
    exact (key n hs u v hh).mpr hp
  · intro u v hl
    obtain ⟨n,⟨hn,hh⟩,hu⟩ := h.unique u v (sub u v hl)
    exact ⟨n,⟨mem_filter.mpr ⟨hn,(key n hn u v hh).mp hl⟩,hh⟩,
      fun m hm => hu m ⟨(mem_filter.mp hm.1).1,hm.2⟩⟩

def Lgap (a b c : ℕ) := Box 0 b (b-a) (c+a)
def Rgap (a b c : ℕ) := Box b 0 (c-a) (b+a)
def Normal (a b c : ℕ) := ∃ S, Paves (join (Lgap a b c) (Rgap a b c)) S ∧
  ∀ n ∈ S, n%2 = 0

theorem reduction {a b c : ℕ} (hv : Valid a b c) : Normal a b c ↔ Gaps a b c := by
  unfold Valid at hv
  have hl : Lgap a b c = Box 0 b (2*((b-a)/2)) (2*((c+a)/2)) := by
    unfold Lgap; congr 1 <;> omega
  have hr : Rgap a b c = Box b 0 (2*((c-a)/2)) (2*((b+a)/2)) := by
    unfold Rgap; congr 1 <;> omega
  constructor
  · rintro ⟨S,⟨x,y,h⟩,he⟩
    have side (n) (hn : n ∈ S) (u v) (hh : Hit x y n u v) :
        (Lgap a b c u v ↔ x n < b) ∧ (Rgap a b c u v ↔ b ≤ x n) := by
      have h0 := (corners h hn).1
      have hm := h.inside n hn u v hh
      have h1 := h.inside n hn (b-a) v
      unfold join Lgap Rgap Hit Box at *
      omega
    have p := restrict h (Lgap a b c) (fun n => x n < b) (fun _ _ => Or.inl)
      (fun n hn u v hh => (side n hn u v hh).1)
    have q := restrict h (Rgap a b c) (fun n => b ≤ x n) (fun _ _ => Or.inr)
      (fun n hn u v hh => (side n hn u v hh).2)
    rw [hl] at p
    rw [hr] at q
    refine ⟨_,_,halve p (fun n hn => he n (mem_filter.mp hn).1),
      halve q (fun n hn => he n (mem_filter.mp hn).1),disjoint_left.mpr ?_⟩
    intro m hm hm'
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hm
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hm'
    obtain ⟨si,xi⟩ := mem_filter.mp hi
    obtain ⟨sj,xj⟩ := mem_filter.mp hj
    have := he i si
    have := he j sj
    rw [show i = j by omega] at xi
    omega
  · rintro ⟨S,T,p,q,dis⟩
    have h := doubleBox p 0 b
    have g := doubleBox q b 0
    rw [← hl] at h
    rw [← hr] at g
    refine ⟨_,glue h g ((disjoint_image (show Function.Injective (fun n : ℕ => 2*n) by
      intro i j hh; dsimp at hh; omega)).mpr dis) ?_,?_⟩
    · unfold Lgap Rgap Box
      intros
      omega
    · intro n hn
      rcases mem_union.mp hn with hs|ht
      · obtain ⟨m,_,rfl⟩ := mem_image.mp hs
        omega
      · obtain ⟨m,_,rfl⟩ := mem_image.mp ht
        omega


def Board (a b c W H : ℕ) (E : Finset ℕ) (x y : ℕ → ℕ) : Prop :=
  (∀ n ∈ E, n%2 = 0) ∧ Cover (Box 0 0 W H) (insert a (insert b (insert c E))) x y

def Real (a b c : ℕ) := ∃ W H E x y, Board a b c W H E x y

variable {a b c W H : ℕ} {E : Finset ℕ} {x y : ℕ → ℕ}

theorem inventory : Real a b c ↔ ∃ W H E, (∀ n ∈ E, n%2 = 0) ∧
    Tiles W H (insert a (insert b (insert c E))) := by
  constructor
  · rintro ⟨W,H,E,x,y,he,h⟩
    exact ⟨W,H,E,he,origin.mpr ⟨x,y,h⟩⟩
  · rintro ⟨W,H,E,he,h⟩
    obtain ⟨x,y,p⟩ := origin.mp h
    exact ⟨W,H,E,x,y,he,p⟩

theorem square (x y n : ℕ) (hn : 0 < n) : Paves (Box x y n n) {n} := by
  refine ⟨fun _ => x,fun _ => y,?_,?_,?_⟩
  · simpa using hn
  · intro m hm
    obtain rfl := mem_singleton.mp hm
    exact fun _ _ h => h
  · intro u v h
    exact ⟨n,⟨mem_singleton_self _,h⟩,fun m hm => mem_singleton.mp hm.1⟩

theorem construct (hv : Valid a b c) (p : Normal a b c) : Real a b c := by
  obtain ⟨S,h,he⟩ := p
  unfold Valid at hv
  have ha : a ∉ S := fun hs => by have := he a hs; omega
  have hb : b ∉ S := fun hs => by have := he b hs; omega
  have hc : c ∉ S := fun hs => by have := he c hs; omega
  have pc := glue (square (b-a) (b+a) c (by omega)) h
    (by simpa using hc) (by unfold join Lgap Rgap Box; intros; omega)
  have pb := glue (square 0 0 b (by omega)) pc
    (by simp [hb,show b ≠ c by omega]) (by unfold join Lgap Rgap Box; intros; omega)
  have pa := glue (square (b-a) b a (by omega)) pb
    (by simp [ha,show a ≠ b by omega,show a ≠ c by omega])
    (by unfold join Lgap Rgap Box; intros; omega)
  have eq : join (Box (b-a) b a a) (join (Box 0 0 b b)
      (join (Box (b-a) (b+a) c c) (join (Lgap a b c) (Rgap a b c)))) =
      Box 0 0 (b+c-a) (a+b+c) := by
    funext u v
    apply propext
    unfold join Lgap Rgap Box
    omega
  rw [eq] at pa
  simp only [singleton_union] at pa
  obtain ⟨X,Y,pav⟩ := pa
  exact ⟨_,_,S,X,Y,he,pav⟩

theorem partitionCard {α : Type} [DecidableEq α] (S : Finset ℕ) (F : ℕ → Finset α)
    (B : Finset α) (inside : ∀ n ∈ S, ∀ z ∈ F n, z ∈ B)
    (unique : ∀ z ∈ B, ∃! n, n ∈ S ∧ z ∈ F n) :
    #B = ∑ n ∈ S, #(F n) := by
  have eq : B = S.biUnion F := by
    ext z
    constructor
    · intro hz
      exact mem_biUnion.mpr (unique z hz).exists
    · intro hz
      obtain ⟨n,hn,hh⟩ := mem_biUnion.mp hz
      exact inside n hn z hh
  rw [eq]
  apply card_biUnion
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro z hz hz'
  exact hij ((unique z (inside i hi z hz)).unique ⟨hi,hz⟩ ⟨hj,hz'⟩)

abbrev sides (a b c : ℕ) (E : Finset ℕ) := insert a (insert b (insert c E))
def On (x : ℕ → ℕ) (n u : ℕ) := x n ≤ u ∧ u < x n+n

theorem Board.bounds (p : Board a b c W H E x y) {n} (hn : n ∈ sides a b c E) :
    x n+n ≤ W ∧ y n+n ≤ H := by
  have hp := p.2.pos n hn
  have hh := (corners p.2 hn).2
  unfold Box at hh
  omega

theorem Board.swap (p : Board a b c W H E x y) : Board a b c H W E y x := by
  refine ⟨p.1,p.2.pos,?_,?_⟩
  · intro n hn u v hh
    have := p.bounds hn
    unfold Hit Box at *
    omega
  · intro u v h
    obtain ⟨n,⟨hn,hh⟩,hu⟩ := p.2.unique v u (by unfold Box at *; omega)
    refine ⟨n,⟨hn,by unfold Hit Box at *; omega⟩,?_⟩
    rintro m ⟨hm,hk⟩
    exact hu m ⟨hm,by unfold Hit Box at *; omega⟩

def flip (W : ℕ) (x : ℕ → ℕ) := fun n => W-(x n+n)

theorem Board.mirror (p : Board a b c W H E x y) :
    Board a b c W H E (flip W x) y := by
  refine ⟨p.1,p.2.pos,?_,?_⟩
  · intro n hn u v hh
    have := p.bounds hn
    unfold Hit Box flip at *
    omega
  · intro u v h
    unfold Box at h
    have key (n) (hn : n ∈ sides a b c E) :
        Hit (flip W x) y n u v ↔ Hit x y n (W-1-u) v := by
      have := p.bounds hn
      unfold Hit Box flip
      omega
    obtain ⟨n,⟨hn,hh⟩,hu⟩ := p.2.unique (W-1-u) v (by unfold Box; omega)
    exact ⟨n,⟨hn,(key n hn).mpr hh⟩,fun m hm => hu m ⟨hm.1,(key m hm.1).mp hm.2⟩⟩

theorem splitMod (hv : Valid a b c) (he : ∀ n ∈ E, n%2 = 0)
    (f : ℕ → ℕ) (d : ℕ) (h : ∀ n ∈ E, f n % d = 0) :
    (∑ n ∈ sides a b c E, f n) % d = (f a + (f b + f c)) % d := by
  unfold Valid at hv
  have ha : a ∉ E := fun hn => by have := he a hn; omega
  have hb : b ∉ E := fun hn => by have := he b hn; omega
  have hc : c ∉ E := fun hn => by have := he c hn; omega
  have hd : d ∣ ∑ n ∈ E, f n := dvd_sum fun n hn => Nat.dvd_of_mod_eq_zero (h n hn)
  unfold sides
  rw [sum_insert (by simp [ha,show a ≠ b by omega,show a ≠ c by omega]),
      sum_insert (by simp [hb,show b ≠ c by omega]), sum_insert hc,
      ← add_assoc (f b), ← add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero,
      Nat.mod_mod]

theorem Board.area (p : Board a b c W H E x y) (hv : Valid a b c) :
    W*H % 4 = 3 := by
  let F := fun n => Ico (x n) (x n+n) ×ˢ Ico (y n) (y n+n)
  have eq := partitionCard (sides a b c E) F (range W ×ˢ range H) (by
    rintro n hn ⟨u,v⟩ hh
    have := p.bounds hn
    simp only [F,mem_product,mem_Ico,mem_range] at hh ⊢
    omega) (by
    rintro ⟨u,v⟩ hh
    simp only [mem_product,mem_range] at hh
    simpa only [F,mem_product,mem_Ico,Hit,Box,and_assoc] using
      p.2.unique u v (by unfold Box; omega))
  simp only [F,card_product,card_range,Nat.card_Ico,Nat.add_sub_cancel_left] at eq
  have sqmod (n : ℕ) : n*n % 4 = n%2 := by
    rw [Nat.mul_mod]
    rcases show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega with h|h|h|h <;>
      rw [h] <;> omega
  rw [eq,splitMod hv p.1 (fun n => n*n) 4 (fun n hn => (sqmod n).trans (p.1 n hn))]
  unfold Valid at hv
  rw [Nat.add_mod, sqmod, Nat.add_mod (b*b), sqmod, sqmod]
  omega


theorem Board.oddHeight (p : Board a b c W H E x y) (hv : Valid a b c) :
    H%2 = 1 := by
  have ha := p.area hv
  have he : (W*H)%2 = 1 := by omega
  rw [Nat.mul_mod] at he
  by_contra hn
  rw [show H%2 = 0 by omega,mul_zero] at he
  contradiction

theorem Board.column (p : Board a b c W H E x y) {u t : ℕ} (hu : u < W) (ht : t ≤ H)
    (stop : ∀ n ∈ sides a b c E, On x n u → y n < t → y n+n ≤ t) :
    t = ∑ n ∈ sides a b c E, if On x n u ∧ y n < t then n else 0 := by
  let F := fun n => if On x n u ∧ y n < t then Ico (y n) (y n+n) else ∅
  have key (n v) : v ∈ F n ↔ Hit x y n u v ∧ y n < t := by
    unfold F
    split
    · rw [mem_Ico]
      unfold On Hit Box at *
      omega
    · simp only [notMem_empty, false_iff]
      unfold On Hit Box at *
      omega
  have eq := partitionCard (sides a b c E) F (range t) (by
    intro n hn v hh
    obtain ⟨⟨hx,hx',_,hy⟩,hl⟩ := (key n v).mp hh
    exact mem_range.mpr (hy.trans_le (stop n hn ⟨hx,hx'⟩ hl))) (by
    intro v hv
    have := mem_range.mp hv
    obtain ⟨n,⟨hn,hh⟩,un⟩ := p.2.unique u v (by unfold Box; omega)
    exact ⟨n,⟨hn,(key n v).mpr ⟨hh,hh.2.2.1.trans_lt this⟩⟩,
      fun i hi => un i ⟨hi.1,((key i v).mp hi.2).1⟩⟩)
  rw [card_range] at eq
  refine eq.trans ?_
  apply sum_congr rfl
  intro n _
  unfold F
  split <;> simp

def Triple (a b c : ℕ) (x : ℕ → ℕ) (u : ℕ) := On x a u ∧ On x b u ∧ On x c u

def Par (A B C : Prop) := (A ∨ B ∨ C) ∧ (A → B → C) ∧ (A → C → B) ∧ (B → C → A)

theorem Board.par (p : Board a b c W H E x y) (hv : Valid a b c) {u} (hu : u < W) :
    Par (On x a u) (On x b u) (On x c u) := by
  have ho := p.oddHeight hv
  have eq := p.column hu le_rfl (fun n hn _ _ => (p.bounds hn).2)
  have he (n) (hn : n ∈ sides a b c E) : y n < H := by
    have := p.bounds hn
    have := p.2.pos n hn
    omega
  let f := fun n => if On x n u ∧ y n < H then n else 0
  have hd := splitMod hv p.1 f 2 (by
    intro n hn
    unfold f
    split
    · exact p.1 n hn
    · rfl)
  change H = ∑ n ∈ sides a b c E, f n at eq
  rw [← eq, ho] at hd
  simp only [f,he a (by simp [sides]),he b (by simp [sides]),he c (by simp [sides]),
    and_true] at hd
  unfold Valid at hv
  unfold Par
  split_ifs at hd <;> first | omega | tauto

theorem Board.evenBase (p : Board a b c W H E x y) {u m} (hu : u < W)
    (hm : m ∈ sides a b c E) (hx : On x m u)
    (only : ∀ n ∈ sides a b c E, On x n u → n = m ∨ n ∈ E) : y m % 2 = 0 := by
  have ht := p.bounds hm
  have eq := p.column hu (show y m ≤ H by omega) (by
    intro n hn hnu hlt
    by_contra! h
    have hh := p.2.unique u (y m) (by have := p.2.pos m hm; unfold Box; omega)
    have hpos := p.2.pos m hm
    have he : n = m := hh.unique ⟨hn,hnu.1,hnu.2,hlt.le,h⟩
      ⟨hm,hx.1,hx.2,le_rfl,by omega⟩
    subst n
    omega)
  apply Nat.mod_eq_zero_of_dvd
  conv => rhs; rw [eq]
  apply dvd_sum
  intro n hn
  split
  · next h =>
      rcases only n hn h.1 with hnm|he
      · subst n; exact (lt_irrefl _ h.2).elim
      · exact Nat.dvd_of_mod_eq_zero (p.1 n he)
  · exact dvd_zero _

theorem Board.width (p : Board a b c W H E x y) (hv : Valid a b c)
    (none : ∀ u, ¬ Triple a b c x u) : W = a+b+c := by
  let S := sides a b c ∅
  let F := fun n => Ico (x n) (x n+n)
  have eq := partitionCard S F (range W) (by
    intro n hn u hh
    have hb := p.bounds (n := n) (by simp [S,sides] at hn; simp [sides]; tauto)
    exact mem_range.mpr ((mem_Ico.mp hh).2.trans_le hb.1)) (by
    intro u hu
    have hh := p.par hv (mem_range.mp hu)
    have hno := none u
    unfold Par On at hh
    unfold Triple On at hno
    simp only [S,sides,mem_insert,notMem_empty,or_false,F,mem_Ico]
    have ex : ∃ n, (n = a ∨ n = b ∨ n = c) ∧ x n ≤ u ∧ u < x n+n := by
      rcases hh.1 with h|h|h
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr (Or.inl rfl),h⟩
      · exact ⟨c,Or.inr (Or.inr rfl),h⟩
    obtain ⟨n,hn⟩ := ex
    refine ⟨n,hn,?_⟩
    rintro m ⟨hm,hm'⟩
    rcases hn with ⟨rfl|rfl|rfl,hn⟩ <;> rcases hm with rfl|rfl|rfl <;> omega)
  unfold Valid at hv
  simp [S,sides,F,sum_insert,show a ≠ b by omega,show a ≠ c by omega,
    show b ≠ c by omega] at eq
  omega


theorem Board.someTriple (p : Board a b c W H E x y) (hv : Valid a b c) :
    (∃ u, Triple a b c x u) ∨ (∃ v, Triple a b c y v) := by
  by_contra! h
  have ha := p.area hv
  rw [p.width hv h.1,p.swap.width hv h.2,Nat.mul_mod] at ha
  unfold Valid at hv
  rcases show (a+b+c)%4 = 1 ∨ (a+b+c)%4 = 3 by omega with he|he <;>
    rw [he] at ha <;> contradiction

theorem Board.extents (p : Board a b c W H E x y) :
    x a+a ≤ W ∧ x b+b ≤ W ∧ x c+c ≤ W ∧
    y a+a ≤ H ∧ y b+b ≤ H ∧ y c+c ≤ H := by
  have ha := p.bounds (n := a) (by simp [sides])
  have hb := p.bounds (n := b) (by simp [sides])
  have hc := p.bounds (n := c) (by simp [sides])
  omega

theorem Board.layout (p : Board a b c W H E x y) (hv : Valid a b c)
    {u} (hu : Triple a b c x u) (order : x b ≤ x c) :
    W = b+c-a ∧ x b = 0 ∧ x a = b-a ∧ x c = b-a := by
  have he := p.extents
  have hp := hv
  unfold Valid at hp
  unfold Triple On at hu
  have edge (i j k : ℕ) (hi : On x i u) (hj : On x j u) (hw : x i+i ≤ W)
      (imp : ∀ t, t < W → On x i t → On x j t → On x k t) :
      x k ≤ max (x i) (x j) ∧ min (x i+i) (x j+j) ≤ x k+k := by
    unfold On at *
    have l := imp (max (x i) (x j)) (by omega) (by omega) (by omega)
    have r := imp (min (x i+i) (x j+j)-1) (by omega) (by omega) (by omega)
    omega
  have hab := edge a b c hu.1 hu.2.1 he.1 (fun _ ht => (p.par hv ht).2.1)
  have hac := edge a c b hu.1 hu.2.2 he.1 (fun _ ht => (p.par hv ht).2.2.1)
  have hbc := edge b c a hu.2.1 hu.2.2 he.2.1 (fun _ ht => (p.par hv ht).2.2.2)
  have hl := (p.par hv (u := 0) (by omega)).1
  have hr := (p.par hv (u := W-1) (by omega)).1
  unfold On at hl hr
  omega

theorem Board.vertical (p : Board a b c W H E x y) (hv : Valid a b c)
    {u} (hu : Triple a b c x u) (order : y b ≤ y c)
    (hx : W = b+c-a ∧ x b = 0 ∧ x a = b-a ∧ x c = b-a) :
    H = a+b+c ∧ y b = 0 ∧ y a = b ∧ y c = b+a := by
  have he := p.extents
  have hp := hv
  unfold Valid at hp
  have h0 := p.evenBase (u := 0) (m := b) (by omega) (by simp [sides])
    (by unfold On; omega) (by
      intro n hn h
      simp only [sides,mem_insert] at hn
      rcases hn with rfl|rfl|rfl|h' <;> unfold On at h <;> first | omega | tauto)
  have h1 := p.evenBase (u := W-1) (m := c) (by omega) (by simp [sides])
    (by unfold On; omega) (by
      intro n hn h
      simp only [sides,mem_insert] at hn
      rcases hn with rfl|rfl|rfl|h' <;> unfold On at h <;> first | omega | tauto)
  have apart (i j : ℕ) (hi : On x i u) (hj : On x j u)
      (si : i ∈ sides a b c E) (sj : j ∈ sides a b c E) (hne : i ≠ j) :
      y i+i ≤ y j ∨ y j+j ≤ y i := by
    by_contra! ho
    have bi := p.bounds si
    have pi := p.2.pos i si
    have pj := p.2.pos j sj
    unfold On at hi hj
    have unique := p.2.unique u (max (y i) (y j)) (by unfold Box; omega)
    exact hne (unique.unique ⟨si,by unfold Hit Box; omega⟩ ⟨sj,by unfold Hit Box; omega⟩)
  have ab := apart a b hu.1 hu.2.1 (by simp [sides]) (by simp [sides]) (by omega)
  have ac := apart a c hu.1 hu.2.2 (by simp [sides]) (by simp [sides]) (by omega)
  have bc := apart b c hu.2.1 hu.2.2 (by simp [sides]) (by simp [sides]) (by omega)
  have ht := p.swap.width hv (by intro v; unfold Triple On; omega)
  omega


theorem Board.extract (p : Board a b c W H E x y) (hv : Valid a b c)
    {u} (hu : Triple a b c x u) (ox : x b ≤ x c) (oy : y b ≤ y c) :
    Normal a b c := by
  have hx := p.layout hv hu ox
  have hy := p.vertical hv hu oy hx
  unfold Valid at hv
  have key (s t) : join (Lgap a b c) (Rgap a b c) s t ↔
      Box 0 0 W H s t ∧ ¬ Hit x y a s t ∧ ¬ Hit x y b s t ∧ ¬ Hit x y c s t := by
    unfold join Lgap Rgap Hit Box
    omega
  refine ⟨E,⟨x,y,fun n hn => p.2.pos n (by simp [hn]),?_,?_⟩,p.1⟩
  · intro n hn s t hh
    have sn : n ∈ sides a b c E := by simp [sides,hn]
    have hb := p.2.inside n sn s t hh
    have un := p.2.unique s t hb
    have he := p.1 n hn
    apply (key s t).mpr
    refine ⟨hb,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have : n = a := un.unique ⟨sn,hh⟩ ⟨by simp,h⟩
      omega
    · have : n = b := un.unique ⟨sn,hh⟩ ⟨by simp,h⟩
      omega
    · have : n = c := un.unique ⟨sn,hh⟩ ⟨by simp,h⟩
      omega
  · intro s t h
    obtain ⟨hb,ha,hb',hc⟩ := (key s t).mp h
    obtain ⟨n,⟨hn,hh⟩,un⟩ := p.2.unique s t hb
    have hE : n ∈ E := by
      simp only [mem_insert] at hn
      rcases hn with rfl|rfl|rfl|he
      · exact (ha hh).elim
      · exact (hb' hh).elim
      · exact (hc hh).elim
      · exact he
    exact ⟨n,⟨hE,hh⟩,fun m hm => un m ⟨by simp [hm.1],hm.2⟩⟩

theorem Board.orientY (p : Board a b c W H E x y) (hv : Valid a b c)
    {u} (hu : Triple a b c x u) (ox : x b ≤ x c) : Normal a b c := by
  rcases le_total (y b) (y c) with h|h
  · exact p.extract hv hu ox h
  · apply p.swap.mirror.swap.extract hv hu ox
    have := p.extents
    unfold Valid at hv
    unfold Triple On at hu
    unfold flip
    by_contra! hbad
    have un := p.2.unique u (y b) (by unfold Box; omega)
    have : b = c := un.unique ⟨by simp,by unfold Hit Box; omega⟩
      ⟨by simp,by unfold Hit Box; omega⟩
    omega

theorem Board.orientX (p : Board a b c W H E x y) (hv : Valid a b c)
    {u} (hu : Triple a b c x u) : Normal a b c := by
  by_cases h : x b ≤ x c
  · exact p.orientY hv hu h
  have hh := p.extents
  have hu' : Triple a b c (flip W x) (W-1-u) := by
    unfold Triple On at hu
    unfold Triple On flip
    omega
  by_cases h' : flip W x b ≤ flip W x c
  · exact p.mirror.orientY hv hu' h'
  -- A strict containment of b in c would force a to cover the whole of b.
  have ha := (p.par hv (u := x b) (by unfold Valid at hv; omega)).2.2.2
  have hb := (p.par hv (u := x b+b-1) (by unfold Valid at hv; omega)).2.2.2
  unfold On at ha hb
  unfold flip at h'
  unfold Valid at hv
  omega

theorem geometry (hv : Valid a b c) : Real a b c ↔ Gaps a b c := by
  refine ⟨?_,fun h => construct hv ((reduction hv).mpr h)⟩
  rintro ⟨W,H,E,x,y,p⟩
  apply (reduction hv).mp
  rcases p.someTriple hv with ⟨u,hu⟩|⟨u,hu⟩
  · exact p.orientX hv hu
  · exact p.swap.orientX hv hu

theorem boardNecessary : Necessary Real :=
  fun _ _ _ hv hr => necessary _ _ _ hv ((geometry hv).mp hr)

theorem boardSufficient {s E : ℕ} (hf : Filling s E) : Sufficient Real (constant s E) :=
  fun _ _ _ hv hg => (geometry hv).mpr (sufficient hf _ _ _ hv hg)

theorem sharp {s E : ℕ} (hf : Filling s E) (N : ℕ) :
    (N%2 = 1 → N/16 * (N.sqrt/4) ≤ #(bad Real N {N}) ∧
      #(bad Real N {N}) ≤ N * (constant s E * (N.sqrt+1))) ∧
    N/8 * (N/16 * (N.sqrt/4)) ≤ #(bad Real N (range (N+1))) ∧
    #(bad Real N (range (N+1))) ≤ (N+1) * (N * (constant s E * (N.sqrt+1))) :=
  ⟨fun ho => slice boardNecessary (boardSufficient hf) ho,
    throughLower boardNecessary N,
    by simpa using upper (N := N) (boardSufficient hf) (range (N+1)) (by simp [Nat.lt_succ_iff])⟩


/-- The order bound on a necessary gap is not by itself sufficient. -/
theorem small : 2*9 ≤ (7-1 : ℕ)^2 ∧ ¬ Real 1 7 9 := by
  refine ⟨by decide,fun h => ?_⟩
  have hv : Valid 1 7 9 := by unfold Valid; decide
  have := obstruction hv ((geometry hv).mp h)
  omega

def allTriples (N : ℕ) := bad (fun _ _ _ => False) N (range (N+1))

theorem denominator (N : ℕ) :
    N/8 * (N/8 * (N/8)) ≤ #(allTriples N) ∧ #(allTriples N) ≤ (N+1)*(N*N) := by
  constructor
  · let code : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun ⟨i,j,k⟩ =>
      (2*(2*(N/8)+i)+1,2*j+1,2*(N/8+k)+1)
    suffices #(range (N/8) ×ˢ range (N/8) ×ˢ range (N/8)) ≤ #(allTriples N) by
      simpa using this
    apply card_le_card_of_injOn code
    · rintro ⟨i,j,k⟩ hp
      simp only [mem_coe,mem_product,mem_range] at hp
      simp only [allTriples,code,mem_coe,mem_bad,mem_range,Valid]
      exact ⟨by omega,by omega,fun h => h⟩
    · rintro ⟨i,j,k⟩ _ ⟨r,s,t⟩ _ he
      simp only [code,Prod.mk.injEq] at he ⊢
      omega
  · suffices allTriples N ⊆ range (N+1) ×ˢ range N ×ˢ range N by
      simpa using card_le_card this
    intro p hp
    simpa only [mem_product,mem_range] using (mem_bad.mp hp).1

/-- Cross-multiplied fraction bounds, avoiding real powers and division by a count. -/
theorem fraction {s E : ℕ} (hf : Filling s E) {N : ℕ} (hn : 64 ≤ N) :
    #(allTriples N) ≤ 16384 * (N.sqrt * #(bad Real N (range (N+1)))) ∧
    N.sqrt * #(bad Real N (range (N+1))) ≤ 16384 * constant s E * #(allTriples N) := by
  have hr : 8 ≤ N.sqrt := Nat.le_sqrt.mpr hn
  have hs : N ≤ 2*(N.sqrt*N.sqrt) := by
    have := Nat.mul_le_mul_right N.sqrt hr
    have := Nat.sqrt_le_add N
    omega
  have h8 : N ≤ 16*(N/8) := by omega
  have h16 : N ≤ 32*(N/16) := by omega
  have h4 : N.sqrt ≤ 8*(N.sqrt/4) := by omega
  have h1 : N+1 ≤ 2*N := by omega
  obtain ⟨hl,hu⟩ := (sharp hf N).2
  obtain ⟨dl,du⟩ := denominator N
  constructor
  · calc
      _ ≤ (N+1)*(N*N) := du
      _ ≤ (2*(16*(N/8))) * (32*(N/16) * (2*(N.sqrt * (8*(N.sqrt/4))))) :=
        Nat.mul_le_mul (h1.trans (Nat.mul_le_mul_left 2 h8))
          (Nat.mul_le_mul h16 (hs.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h4))))
      _ = 16384 * (N.sqrt * (N/8 * (N/16 * (N.sqrt/4)))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)
  · calc
      _ ≤ N.sqrt * ((N+1) * (N * (constant s E * (N.sqrt+1)))) := Nat.mul_le_mul_left _ hu
      _ ≤ N.sqrt * ((2*N) * (N * (constant s E * (2*N.sqrt)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))
      _ = 4 * constant s E * (N * (N * (N.sqrt*N.sqrt))) := by ring
      _ ≤ 4 * constant s E * (16*(N/8) * (16*(N/8) * (16*(N/8)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h8 (Nat.mul_le_mul h8 ((Nat.sqrt_le N).trans h8)))
      _ = 16384 * constant s E * (N/8 * (N/8 * (N/8))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ dl

/- Direct positive test of the reverse implication, using the nine-square
dissection of a 32 × 33 rectangle. -/
set_option maxHeartbeats 800000 in
theorem bouwkamp : Real 1 129 131 := by
  have hv : Valid 1 129 131 := by unfold Valid; decide
  apply (geometry hv).mpr
  change Pair 64 66 65 65
  have p0 := square 0 0 18 (by decide)
  have p1 := glue (square 18 0 14 (by decide)) p0 (by decide)
    (by intro u v; simp only [Box]; omega)
  have p2 := glue (square 18 14 4 (by decide)) p1 (by decide)
    (by intro u v; simp only [join,Box]; omega)
  have p3 := glue (square 22 14 10 (by decide)) p2 (by decide)
    (by intro u v; simp only [join,Box]; omega)
  have p4 := glue (square 0 18 15 (by decide)) p3 (by decide)
    (by intro u v; simp only [join,Box]; omega)
  have p5 := glue (square 15 18 7 (by decide)) p4 (by decide)
    (by intro u v; simp only [join,Box]; omega)
  have p6 := glue (square 22 24 1 (by decide)) p5 (by decide)
    (by intro u v; simp only [join,Box]; omega)
  have p7 := glue (square 23 24 9 (by decide)) p6 (by decide)
    (by intro u v; simp only [join,Box]; omega)
  have p8 := glue (square 15 25 8 (by decide)) p7 (by decide)
    (by intro u v; simp only [join,Box]; omega)
  have eq : join (Box 15 25 8 8) (join (Box 23 24 9 9) (join (Box 22 24 1 1) (join (Box 15 18 7 7) (join (Box 0 18 15 15) (join (Box 22 14 10 10) (join (Box 18 14 4 4) (join (Box 18 0 14 14) (Box 0 0 18 18)))))))) =
      Box 0 0 32 33 := by
    funext u v
    apply propext
    simp only [join,Box]
    omega
  rw [eq] at p8
  have left := origin.mpr (doubleBox (origin.mpr p8) 0 0)
  exact ⟨_,_,left,origin.mpr (square 0 0 65 (by decide)),by decide⟩

end
end Rect
