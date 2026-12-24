module

public import ConnectedSquares.Checker
public import Mathlib.Tactic

/-!
# The checker is correct

`Tiling K` describes a tiling of the plane by squares with different integer sides at integer
positions that contains the sides `1, …, K` and in which each of the squares `2, …, K` touches a
smaller one. `Refuted K s` says that no such tiling is described by the state `s`. The main result
is `refuted_of_run`: a state with a certificate that `run` accepts is refuted.
-/

@[expose] public section

namespace ConnectedSquares

/-- A tiling at integer positions; the square of side `n ∈ S` consists of the cells `(i, j)` with
`X n ≤ i < X n + n` and `Y n ≤ j < Y n + n`. Among the squares `1, …, K`, each one after the first
touches a smaller one. -/
structure Tiling (K : ℕ) where
  S : Set ℕ
  X : ℕ → ℤ
  Y : ℕ → ℤ
  pos : ∀ n ∈ S, 1 ≤ n
  apart : ∀ m ∈ S, ∀ n ∈ S, m ≠ n →
    X m + m ≤ X n ∨ X n + n ≤ X m ∨ Y m + m ≤ Y n ∨ Y n + n ≤ Y m
  cover : ∀ i j : ℤ, ∃ n ∈ S, (X n ≤ i ∧ i < X n + n) ∧ (Y n ≤ j ∧ j < Y n + n)
  mem : ∀ n, 1 ≤ n → n ≤ K → n ∈ S
  touch : ∀ n, 2 ≤ n → n ≤ K → ∃ m, 1 ≤ m ∧ m < n ∧
    (X m ≤ X n + n ∧ X n ≤ X m + m) ∧ (Y m ≤ Y n + n ∧ Y n ≤ Y m + m)

variable {K : ℕ}

/-- The square `q` belongs to the tiling. -/
def Tiling.Has (T : Tiling K) (q : Sq) : Prop := q.s ∈ T.S ∧ T.X q.s = q.x ∧ T.Y q.s = q.y

/-- An interval of length `s` that starts at `X` has its end at the corner `x`. -/
def EndsAt (r : Bool) (x : ℕ) (X : ℤ) (s : ℕ) : Prop := if r then X + s = x + 1 else X = x

/-- The tile of side `s` has its corner at `c`. -/
def Tiling.At (T : Tiling K) (c : Corner) (s : ℕ) : Prop :=
  s ∈ T.S ∧ EndsAt c.r c.x (T.X s) s ∧ EndsAt c.u c.y (T.Y s) s

/-- What the state claims about the tiling. -/
structure Tiling.Fits (T : Tiling K) (s : State) : Prop where
  small : ∀ n, 1 ≤ n → n < s.m → ∃ q ∈ s.sq, q.s = n
  sq : ∀ q ∈ s.sq, T.Has q
  cs : ∀ c ∈ s.cs, ∃ n, c.b ≤ n ∧ T.At c n

/-- No tiling fits the state. -/
def Refuted (K : ℕ) (s : State) : Prop := ∀ T : Tiling K, ¬T.Fits s

/-! ### Control flow -/

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

theorem read_eq (c : ℕ) (k : ℕ → ℕ → Option ℕ) : read c k = k (c % 4096) (c / 4096) := by
  simp only [read, force_eq]; rfl

theorem nth_mem {α : Type} {l : List α} {i : ℕ} {a : α} (h : nth l i = some a) : a ∈ l := by
  induction l generalizing i with
  | nil => simp [nth] at h
  | cons e l ih =>
    cases i with
    | zero => simp only [nth, Option.some.injEq] at h; simp [h]
    | succ i => exact List.mem_cons_of_mem _ (ih h)

theorem mem_put {α : Type} {l : List α} {i : ℕ} {a e : α} (h : e ∈ put a l i) : e = a ∨ e ∈ l := by
  induction l generalizing i with
  | nil => simp [put] at h
  | cons d l ih =>
    cases i with
    | zero => simp only [put, List.mem_cons] at h ⊢; tauto
    | succ i =>
      simp only [put, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact .inr (.inl h)
      · exact (ih h).imp id .inr

theorem withNth_eq {α : Type} {l : List α} {i : ℕ} {k : α → Option ℕ} {c : ℕ}
    (h : withNth l i k = some c) : ∃ a ∈ l, k a = some c := by
  unfold withNth at h
  split at h
  · simp at h
  · exact ⟨_, nth_mem ‹_›, h⟩

theorem andThen_eq {o : Option ℕ} {k : ℕ → Option ℕ} {c : ℕ} (h : andThen o k = some c) :
    ∃ d, o = some d ∧ k d = some c := by
  unfold andThen at h
  split at h
  · simp at h
  · exact ⟨_, rfl, h⟩

theorem guard_eq {b : Bool} {k : Option ℕ} {c : ℕ} (h : guard b k = some c) :
    b = true ∧ k = some c := by
  cases b
  · simp [guard] at h
  · exact ⟨rfl, h⟩

theorem low_eq {r : Bool} {x b : ℕ} {k : ℕ → Option ℕ} {c : ℕ} (h : low r x b k = some c) :
    ∃ a : ℕ, (∀ X : ℤ, EndsAt r x X b → X = a) ∧ k a = some c := by
  cases r
  · exact ⟨x, fun X hX => by simpa [EndsAt] using hX, h⟩
  · obtain ⟨h₁, h₂⟩ := guard_eq h
    rw [force_eq] at h₂
    refine ⟨_, fun X hX => ?_, h₂⟩
    simp only [Nat.ble_eq, EndsAt, ite_true, Nat.sub_eq, Nat.succ_eq_add_one] at *
    omega

/-! ### One axis -/

theorem hit₁_spec {r : Bool} {x b a l s : ℕ} {X : ℤ} (h : hit₁ r x b a l = true)
    (hX : EndsAt r x X s) (hs : b ≤ s) : X < a + l ∧ a < X + s := by
  cases r <;> simp [hit₁, EndsAt] at h hX <;> omega

theorem fit₁_of {r : Bool} {x a l : ℕ} (h : EndsAt r x (a : ℤ) l) : fit₁ r x a l = true := by
  cases r <;> simp [fit₁, EndsAt] at h ⊢ <;> omega

theorem meet₁_spec {r r' : Bool} {x b x' b' s s' : ℕ} {X X' : ℤ}
    (h : meet₁ r x b r' x' b' = true) (hX : EndsAt r x X s) (hX' : EndsAt r' x' X' s')
    (hs : b ≤ s) (hs' : b' ≤ s') : X < X' + s' ∧ X' < X + s := by
  cases r <;> cases r' <;> simp [meet₁, EndsAt] at h hX hX' <;> omega

theorem same₁_of {r r' : Bool} {x x' s : ℕ} {X : ℤ} (h : EndsAt r x X s) (h' : EndsAt r' x' X s) :
    same₁ r x r' x' s = true := by
  cases r <;> cases r' <;> simp [same₁, EndsAt] at h h' ⊢ <;> omega

/-! ### The rules -/

variable {T : Tiling K}

theorem Tiling.Has.eq {p q : Sq} (hp : T.Has p) (hq : T.Has q) (h : p.s = q.s) : p = q := by
  obtain ⟨s, x, y⟩ := p
  obtain ⟨s', x', y'⟩ := q
  obtain ⟨-, h₁, h₂⟩ := hp
  obtain ⟨-, h₃, h₄⟩ := hq
  simp only at h h₁ h₂ h₃ h₄
  subst h
  simp only [Sq.mk.injEq, true_and]
  omega

/-- Tiles whose intervals meet on both axes are equal. -/
theorem Tiling.eq_of_meet (T : Tiling K) {m n : ℕ} (hm : m ∈ T.S) (hn : n ∈ T.S)
    (hx : T.X m < T.X n + n ∧ T.X n < T.X m + m) (hy : T.Y m < T.Y n + n ∧ T.Y n < T.Y m + m) :
    m = n := by
  by_contra h
  have := T.apart m hm n hn h
  omega

theorem fits_of {c : Corner} {q : Sq} (hq : T.Has q) (h : T.At c q.s) : c.fits q = true := by
  obtain ⟨-, h₁, h₂⟩ := hq
  obtain ⟨-, h₃, h₄⟩ := h
  rw [h₁] at h₃
  rw [h₂] at h₄
  simp [Corner.fits, fit₁_of h₃, fit₁_of h₄]

/-- Rule 0: the tile at a corner cannot meet a placed square. -/
theorem not_blocked {c : Corner} {q : Sq} {n : ℕ} (hq : T.Has q) (hn : c.b ≤ n) (hc : T.At c n) :
    blocked c q = false := by
  by_contra h
  simp only [blocked, Corner.meets, Bool.not_eq_false, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, h⟩ := h
  have hx := hit₁_spec hx hc.2.1 hn
  have hy := hit₁_spec hy hc.2.2 hn
  have e : n = q.s := T.eq_of_meet hc.1 hq.1 (by rw [hq.2.1]; exact hx) (by rw [hq.2.2]; exact hy)
  subst e
  simp [fits_of hq hc] at h
  omega

/-- Rule 3: the tile at a corner is no square placed elsewhere. -/
theorem not_usedAway {c : Corner} {q : Sq} (hq : T.Has q) (hc : T.At c c.b) :
    usedAway c q = false := by
  by_contra h
  simp only [usedAway, Bool.not_eq_false, Bool.and_eq_true] at h
  rw [← Nat.eq_of_beq_eq_true h.1] at hc
  simp [fits_of hq hc] at h

theorem EndsAt.side {r r' : Bool} {x x' s : ℕ} {X : ℤ} (h : EndsAt r x X s)
    (h' : EndsAt r' x' X s) (hr : Bool.xor r r' = true) :
    (match (generalizing := false) r with
      | true => Nat.sub (Nat.succ x) x'
      | false => Nat.sub (Nat.succ x') x) = s := by
  cases r <;> cases r' <;> simp [EndsAt] at h h' hr ⊢ <;> omega

/-- Rule 1: the tiles at two corners are equal or do not meet. -/
theorem not_clash {c d : Corner} {q : Sq} {n k : ℕ} (hq : T.Has q) (hn : c.b ≤ n) (hc : T.At c n)
    (hk : d.b ≤ k) (hd : T.At d k) : clash c d q = false := by
  by_contra h
  simp only [clash, Bool.not_eq_false, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, h⟩ := h
  obtain rfl : n = k := T.eq_of_meet hc.1 hd.1 (meet₁_spec hx hc.2.1 hd.2.1 hn hk)
    (meet₁_spec hy hc.2.2 hd.2.2 hn hk)
  have side : clash.sideTest c d q n = false := by
    have h₁ : T.At ⟨c.r, c.u, c.x, c.y, n⟩ n := hc
    simp only [clash.sideTest, force_eq, same₁_of hc.2.1 hd.2.1, same₁_of hc.2.2 hd.2.2,
      not_blocked hq le_rfl h₁, not_usedAway hq h₁]
    have lt : ∀ b ≤ n, Nat.blt n b = false := fun b hb => by
      rw [← Bool.not_eq_true, Nat.blt_eq]
      omega
    simp [lt _ hn, lt _ hk]
  cases hr : Bool.xor c.r d.r <;> cases hu : Bool.xor c.u d.u <;> simp only [hr, hu] at h
  · have e₁ := same₁_of hc.2.1 hd.2.1
    have e₂ := same₁_of hc.2.2 hd.2.2
    cases h₁ : c.r <;> cases h₂ : c.u <;> simp_all [same₁]
  · have := (congrArg (clash.sideTest c d q) (hc.2.2.side hd.2.2 hu)).symm.trans h
    simp [side] at this
  all_goals
    have := (congrArg (clash.sideTest c d q) (hc.2.1.side hd.2.1 hr)).symm.trans h
    simp [side] at this

theorem has_iff {q : Sq} {x y : ℕ} : q.has x y = true ↔
    (q.x ≤ x ∧ x < q.x + q.s) ∧ (q.y ≤ y ∧ y < q.y + q.s) := by
  simp [Sq.has, and_assoc]

theorem touches_iff {p q : Sq} : p.touches q = true ↔
    (p.x ≤ q.x + q.s ∧ q.x ≤ p.x + p.s) ∧ (p.y ≤ q.y + q.s ∧ q.y ≤ p.y + p.s) := by
  simp [Sq.touches, and_assoc]

/-- Rule 11: the tile on a free cell between two neighbours in placed squares. -/
theorem corner_spec {s : State} (hT : T.Fits s) {r u : Bool} {x y : ℕ} {p q : Sq} (hp : p ∈ s.sq)
    (hq : q ∈ s.sq) (h : isCorner r u x y p q s.sq = true) :
    ∃ n, s.m ≤ n ∧ T.At ⟨r, u, x, y, s.m⟩ n := by
  simp only [isCorner, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  obtain ⟨n, hn, hx, hy⟩ := T.cover x y
  have free : ∀ a ∈ s.sq, a.s ≠ n := by
    rintro a ha rfl
    have h₄ := h₃ a ha
    obtain ⟨-, e₁, e₂⟩ := hT.sq a ha
    rw [e₁] at hx
    rw [e₂] at hy
    rw [← Bool.not_eq_true, has_iff] at h₄
    omega
  have hm : s.m ≤ n := by
    by_contra hlt
    obtain ⟨a, ha, e⟩ := hT.small n (T.pos n hn) (by omega)
    exact free a ha e
  obtain ⟨p₁, p₂, p₃⟩ := hT.sq p hp
  obtain ⟨q₁, q₂, q₃⟩ := hT.sq q hq
  have ap := T.apart p.s p₁ n hn (free p hp)
  have aq := T.apart q.s q₁ n hn (free q hq)
  rw [p₂, p₃] at ap
  rw [q₂, q₃] at aq
  refine ⟨n, hm, hn, ?_, ?_⟩
  · cases r <;> simp [has_iff, EndsAt] at h₁ ⊢ <;> omega
  · cases u <;> simp [has_iff, EndsAt] at h₂ ⊢ <;> omega

/-- Rule 5: every square up to `K` touches a smaller one. -/
theorem not_isApart {s : State} (hT : T.Fits s) {q : Sq} (hq : q ∈ s.sq) (h₂ : 2 ≤ q.s)
    (hK : q.s ≤ K) (hm : q.s ≤ s.m) : isApart q s.sq = false := by
  by_contra h
  simp only [isApart, Bool.not_eq_false, List.all_eq_true] at h
  obtain ⟨n, h1, hn, hx, hy⟩ := T.touch q.s h₂ hK
  obtain ⟨a, ha, rfl⟩ := hT.small n h1 (by omega)
  have := h a ha
  obtain ⟨-, a₂, a₃⟩ := hT.sq a ha
  obtain ⟨-, q₂, q₃⟩ := hT.sq q hq
  rw [a₂, q₂] at hx
  rw [a₃, q₃] at hy
  rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, touches_iff, Nat.ble_eq] at this
  omega

/-! ### Positions of the next square -/

theorem walk_spec {s : State} (hT : T.Fits s) {R : List Sq} (hR : ∀ q ∈ R, ¬T.Has q) {v : Bool}
    {a hi f cur c d : ℕ} (h : walk s.m s.sq s.cs R v a hi f cur c = some d) :
    ∀ t, cur ≤ t → t ≤ hi → ¬T.Has (onLine v s.m a t) := by
  induction f generalizing cur c with
  | zero => simp [walk] at h
  | succ f ih =>
    intro t h₁ h₂ ht
    rw [walk] at h
    split at h
    · simp only [Nat.blt_eq] at *; omega
    rw [read_eq] at h
    split at h
    · obtain ⟨q, hq, h⟩ := withNth_eq h
      obtain ⟨g, h⟩ := guard_eq h
      rw [force_eq] at h
      by_cases hc : q.beyond v ≤ t
      · exact ih h t hc h₂ ht
      have hs := hT.sq q hq
      simp only [Bool.and_eq_true, Bool.not_eq_true', Sq.meets, Nat.blt_eq] at g
      refine Nat.ne_of_beq_eq_false g.1 (T.eq_of_meet hs.1 (n := s.m) ?_ ?_ ?_)
      all_goals
        cases v <;> simp only [Tiling.Has, onLine, Sq.beyond, Nat.add_eq] at * <;>
        obtain ⟨ht₀, ht₁, ht₂⟩ := ht <;> obtain ⟨-, hs₁, hs₂⟩ := hs <;>
        first | exact ht₀ | (rw [hs₁, ht₁]; omega) | (rw [hs₂, ht₂]; omega)
    · obtain ⟨q, hq, h⟩ := withNth_eq h
      obtain ⟨g, h⟩ := guard_eq h
      rw [force_eq] at h
      by_cases hc : q.beyond v ≤ t
      · exact ih h t hc h₂ ht
      obtain ⟨n, hn, hq₀, hq₁, hq₂⟩ := hT.cs q hq
      simp only [Bool.and_eq_true, Corner.meets, Nat.blt_eq] at g
      have e : n = s.m := by
        refine T.eq_of_meet hq₀ (n := s.m) ?_ ?_ ?_
        all_goals
          cases v <;> simp only [Tiling.Has, onLine] at ht g <;>
          obtain ⟨ht₀, ht₁, ht₂⟩ := ht <;>
          first
          | exact ht₀
          | (rw [ht₁]
             cases hr : q.r <;>
             simp [hr, hit₁, EndsAt, Corner.beyond] at g hq₁ hc <;> omega)
          | (rw [ht₂]
             cases hr : q.u <;>
             simp [hr, hit₁, EndsAt, Corner.beyond] at g hq₂ hc <;> omega)
      omega
    · obtain ⟨q, hq, h⟩ := withNth_eq h
      obtain ⟨g, h⟩ := guard_eq h
      rw [force_eq] at h
      by_cases hc : cur + 1 ≤ t
      · exact ih h t hc h₂ ht
      obtain rfl : t = cur := by omega
      simp only [Bool.and_eq_true, Nat.beq_eq] at g
      apply hR q hq
      have e : q = onLine v s.m a t := by
        obtain ⟨q₁, q₂, q₃⟩ := q
        cases v <;> simp only [onLine, Sq.mk.injEq] at g ⊢ <;> tauto
      rwa [e]

theorem lines_spec {s : State} (hT : T.Fits s) {R : List Sq} (hR : ∀ q ∈ R, ¬T.Has q)
    (hm : s.m ∈ T.S) {l : List Sq} (hl : ∀ q ∈ l, q ∈ s.sq) {c d : ℕ}
    (h : lines s.m s.sq s.cs R l c = some d) : ∀ q ∈ l, q.s < s.m →
      ¬((T.X q.s ≤ T.X s.m + s.m ∧ T.X s.m ≤ T.X q.s + q.s) ∧
        (T.Y q.s ≤ T.Y s.m + s.m ∧ T.Y s.m ≤ T.Y q.s + q.s)) := by
  induction l generalizing c with
  | nil => simp
  | cons p l ih =>
    have ih' := fun c => ih (c := c) fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [lines] at h
    split at h
    · rename_i hp
      intro q hq hs
      rcases List.mem_cons.1 hq with rfl | hq
      · simp [← Bool.not_eq_true, Nat.blt_eq] at hp; omega
      · exact ih' _ h q hq hs
    · obtain ⟨g, h⟩ := guard_eq h
      simp only [force_eq] at h
      obtain ⟨c₁, w₁, h⟩ := andThen_eq h
      obtain ⟨c₂, w₂, h⟩ := andThen_eq h
      obtain ⟨c₃, w₃, h⟩ := andThen_eq h
      obtain ⟨c₄, w₄, h⟩ := andThen_eq h
      intro q hq hs
      rcases List.mem_cons.1 hq with rfl | hq
      · rintro ⟨hx, hy⟩
        obtain ⟨q₁, q₂, q₃⟩ := hT.sq q (hl q (by simp))
        have ap := T.apart q.s q₁ s.m hm hs.ne
        rw [q₂] at hx ap
        rw [q₃] at hy ap
        simp only [Bool.and_eq_true, Nat.ble_eq] at g
        obtain ⟨x, hx'⟩ := Int.eq_ofNat_of_zero_le (a := T.X s.m) (by omega)
        obtain ⟨y, hy'⟩ := Int.eq_ofNat_of_zero_le (a := T.Y s.m) (by omega)
        rw [hx'] at hx ap
        rw [hy'] at hy ap
        have w₁ := walk_spec hT hR w₁ y
        have w₂ := walk_spec hT hR w₂ y
        have w₃ := walk_spec hT hR w₃ x
        have w₄ := walk_spec hT hR w₄ x
        simp only [onLine, Tiling.Has, Nat.sub_eq, Nat.add_eq] at w₁ w₂ w₃ w₄
        rcases ap with ap | ap | ap | ap
        · exact w₂ (by omega) (by omega) ⟨hm, by omega, hy'⟩
        · exact w₁ (by omega) (by omega) ⟨hm, by omega, hy'⟩
        · exact w₄ (by omega) (by omega) ⟨hm, hx', by omega⟩
        · exact w₃ (by omega) (by omega) ⟨hm, hx', by omega⟩
      · exact ih' _ h q hq hs

theorem children_spec {m : ℕ} {chk : Sq → ℕ → Option ℕ} {k : List Sq → ℕ → Option ℕ}
    {P : Sq → Prop} (hchk : ∀ q c d, chk q c = some d → P q) {n : ℕ} {R : List Sq}
    (hR : ∀ q ∈ R, P q) {c d : ℕ} (h : children m chk k n R c = some d) :
    ∃ R' c', (∀ q ∈ R', P q) ∧ k R' c' = some d := by
  induction n generalizing R c with
  | zero => exact ⟨R, c, hR, h⟩
  | succ n ih =>
    simp only [children, read_eq] at h
    obtain ⟨c', h₁, h⟩ := andThen_eq h
    refine ih ?_ h
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hchk _ _ _ h₁
    · exact hR q hq

/-! ### Edges of the outline -/

/-- Exchange of the coordinates. -/
def Tiling.swap (T : Tiling K) : Tiling K where
  S := T.S
  X := T.Y
  Y := T.X
  pos := T.pos
  apart m hm n hn h := by have := T.apart m hm n hn h; tauto
  cover i j := by
    obtain ⟨n, hn, h₁, h₂⟩ := T.cover j i
    exact ⟨n, hn, h₂, h₁⟩
  mem := T.mem
  touch n h₁ h₂ := by
    obtain ⟨m, hm, hmn, h₃, h₄⟩ := T.touch n h₁ h₂
    exact ⟨m, hm, hmn, h₄, h₃⟩

/-- Exchange the coordinates if `v` is false. -/
def Tiling.turn (T : Tiling K) (v : Bool) : Tiling K :=
  match v with
  | true => T
  | false => T.swap

theorem Tiling.turn_S (T : Tiling K) (v : Bool) : (T.turn v).S = T.S := by cases v <;> rfl

theorem Tiling.Has.turn {q : Sq} (h : T.Has q) (v : Bool) : (T.turn v).Has (q.turn v) := by
  cases v
  · exact ⟨h.1, h.2.2, h.2.1⟩
  · exact h

theorem Tiling.turn_at {c : Corner} {n : ℕ} (v : Bool) :
    (T.turn v).At (c.turn v) n ↔ T.At c n := by
  cases v
  · exact and_congr_right fun _ => and_comm
  · exact Iff.rfl

theorem Sq.turn_s (q : Sq) (v : Bool) : (q.turn v).s = q.s := by cases v <;> rfl

theorem Corner.turn_b (c : Corner) (v : Bool) : (c.turn v).b = c.b := by cases v <;> rfl

/-- An interval of length `s` that starts at `X` contains the last cell of the edge of length `L`
that starts at `x`, and the first cell after it. -/
def PassesEnd (r : Bool) (x L : ℕ) (X : ℤ) (s : ℕ) : Prop :=
  if r then X + L ≤ x ∧ x + 1 < X + s + L else X < x + L ∧ x + L < X + s

theorem floor_spec {sq : List Sq} {v : Bool} {y hi f cur c d : ℕ}
    (h : floor sq v y hi f cur c = some d) :
    ∀ i, cur ≤ i → i ≤ hi → ∃ q ∈ sq, (q.turn v).has i y = true := by
  induction f generalizing cur c with
  | zero => simp [floor] at h
  | succ f ih =>
    intro i h₁ h₂
    rw [floor] at h
    split at h
    · simp only [Nat.blt_eq] at *; omega
    rw [read_eq] at h
    obtain ⟨q, hq, h⟩ := withNth_eq h
    obtain ⟨g, h⟩ := guard_eq h
    rw [force_eq] at h
    by_cases hi : (q.turn v).x + q.s ≤ i
    · exact ih h i hi h₂
    · refine ⟨q, hq, ?_⟩
      rw [has_iff, q.turn_s] at g ⊢
      omega

theorem span_eq {r : Bool} {x l : ℕ} {k : ℕ → ℕ → Option ℕ} {c : ℕ} (h : span r x l k = some c) :
    ∃ lo hi : ℕ, lo + l = hi ∧ (if r then hi = x else lo = x) ∧ k lo hi = some c := by
  cases r
  · rw [span, force_eq] at h
    exact ⟨_, _, rfl, by simp, h⟩
  · obtain ⟨g, h⟩ := guard_eq h
    rw [force_eq] at h
    exact ⟨_, _, Nat.sub_add_cancel (Nat.le_of_ble_eq_true g), by simp, h⟩

theorem below_eq {u : Bool} {y : ℕ} {k : ℕ → Option ℕ} {c : ℕ} (h : below u y k = some c) :
    ∃ y' : ℕ, (if u then y' = y + 1 else y' + 1 = y) ∧ k y' = some c := by
  cases u
  · obtain ⟨g, h⟩ := guard_eq h
    rw [force_eq] at h
    rw [Nat.blt_eq] at g
    exact ⟨_, by simp only [Nat.pred_eq_sub_one]; simp; omega, h⟩
  · exact ⟨_, by simp, h⟩

/-- Some tile on the edge at the corner `e` passes its end. -/
theorem passes_spec {s : State} (hT : T.Fits s) {v : Bool} {e : Corner} {n L c d : ℕ}
    (hn : e.b ≤ n) (he : (T.turn v).At e n) (h : passes s.m s.sq v e L c = some d) :
    ∃ k ∈ T.S, EndsAt e.u e.y ((T.turn v).Y k) k ∧ PassesEnd e.r e.x L ((T.turn v).X k) k := by
  have hs : ∀ a ∈ s.sq, (T.turn v).Has (a.turn v) := fun a ha => (hT.sq a ha).turn v
  rw [← T.turn_S v]
  have small := hT.small
  generalize T.turn v = T at *
  obtain ⟨hnS, hX, hY⟩ := he
  obtain ⟨hL, h⟩ := guard_eq h
  rw [Nat.blt_eq] at hL
  -- a tile at the corner with side above `L` passes the end
  have long (hLn : L < n) : PassesEnd e.r e.x L (T.X n) n := by
    revert hX
    cases e.r <;> simp only [EndsAt, PassesEnd, ite_true, ite_false, Bool.false_eq_true] <;> omega
  rw [read_eq] at h
  split at h
  · obtain ⟨g, -⟩ := guard_eq h
    rw [Nat.blt_eq] at g
    exact ⟨n, hnS, hY, long (by omega)⟩
  obtain ⟨q, hq, h⟩ := withNth_eq h
  obtain ⟨g, h⟩ := guard_eq h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq] at g
  obtain ⟨lo, hi, hlo, hx, h⟩ := span_eq h
  obtain ⟨y, hy, h⟩ := below_eq h
  obtain ⟨free, h⟩ := guard_eq h
  have hfloor := floor_spec h
  rw [Nat.pred_eq_sub_one] at hlo
  -- a tile that covers a cell of the edge is not placed, and it stands on the edge
  have key : ∀ k ∈ T.S, ∀ i : ℕ, lo ≤ i → i ≤ hi → (T.X k ≤ i ∧ (i : ℤ) < T.X k + k) →
      (T.Y k ≤ e.y ∧ (e.y : ℤ) < T.Y k + k) →
      s.m ≤ k ∧ k ≠ L ∧ EndsAt e.u e.y (T.Y k) k := by
    intro k hk i h₁ h₂ hkx hky
    have new : ∀ a ∈ s.sq, a.s ≠ k := by
      rintro a ha rfl
      have ha' := List.all_eq_true.1 free a ha
      obtain ⟨-, a₁, a₂⟩ := hs a ha
      rw [a.turn_s] at a₁ a₂
      simp only [Sq.meetsRow, a.turn_s, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
        Nat.ble_eq, Nat.blt_eq, Nat.add_eq] at ha'
      omega
    refine ⟨?_, fun e => new q hq (g.1.trans e.symm), ?_⟩
    · by_contra hlt
      obtain ⟨a, ha, e⟩ := small k (T.pos k hk) (by omega)
      exact new a ha e
    · obtain ⟨a, ha, hai⟩ := hfloor i h₁ h₂
      obtain ⟨a₀, a₁, a₂⟩ := hs a ha
      have ap := T.apart _ a₀ k hk (by rw [a.turn_s]; exact new a ha)
      rw [has_iff] at hai
      rw [a₁, a₂] at ap
      revert hy
      cases e.u <;> simp only [EndsAt, ite_true, ite_false, Bool.false_eq_true] <;> omega
  have hn1 := T.pos n hnS
  have hYn : T.Y n ≤ e.y ∧ (e.y : ℤ) < T.Y n + n := by
    revert hY
    cases e.u <;> simp only [EndsAt, ite_true, ite_false, Bool.false_eq_true] <;> omega
  obtain ⟨hm, hne, -⟩ := key n hnS e.x
    (by revert hx; cases e.r <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega)
    (by revert hx; cases e.r <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega)
    (by revert hX; cases e.r <;>
          simp only [EndsAt, ite_true, ite_false, Bool.false_eq_true] <;> omega) hYn
  by_cases hLn : L < n
  · exact ⟨n, hnS, hY, long hLn⟩
  -- otherwise the next tile passes the end
  obtain ⟨i, hi', hin⟩ : ∃ i : ℕ, (lo ≤ i ∧ i ≤ hi) ∧ if e.r then i + n = e.x else i = e.x + n := by
    revert hx
    cases e.r <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> intro hx
    · exact ⟨e.x + n, by omega, rfl⟩
    · exact ⟨e.x - n, by omega, by omega⟩
  obtain ⟨k, hk, hkx, hky⟩ := T.cover i e.y
  obtain ⟨hkm, -, hkY⟩ := key k hk i hi'.1 hi'.2 hkx hky
  refine ⟨k, hk, hkY, ?_⟩
  by_cases hnk : n = k
  · subst hnk
    revert hX hin
    cases e.r <;> simp only [EndsAt, ite_true, ite_false, Bool.false_eq_true] <;> omega
  have ap := T.apart n hnS k hk hnk
  revert hX hin hx
  cases e.r <;> simp only [EndsAt, PassesEnd, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- Rule 8: at a convex vertex, tiles cannot pass the ends of both edges. -/
theorem not_vertex {s : State} (hT : T.Fits s) {a b : Corner} (ha : a ∈ s.cs) (hb : b ∈ s.cs)
    {L M c c' d d' : ℕ} (hr : Bool.xor a.r (!b.r) = true) (hL : endsBefore a.r a.x L b.x = true)
    (hM : endsBefore b.u b.y M a.y = true) (h : passes s.m s.sq true a L c = some c')
    (h' : passes s.m s.sq false (b.turn false) M d = some d') : False := by
  obtain ⟨n, hn, hc⟩ := hT.cs a ha
  obtain ⟨k, hk, hd⟩ := hT.cs b hb
  obtain ⟨p, hp, hpy, hpx⟩ := passes_spec hT hn ((T.turn_at true).2 hc) h
  obtain ⟨q, hq, hqx, hqy⟩ := passes_spec hT (by rwa [b.turn_b]) ((T.turn_at false).2 hd) h'
  have hp1 := T.pos p hp
  have hq1 := T.pos q hq
  simp only [Tiling.turn, Tiling.swap, Corner.turn] at hpy hpx hqx hqy
  have bx : T.X q ≤ b.x ∧ (b.x : ℤ) < T.X q + q := by
    revert hqx
    cases b.r <;> simp only [EndsAt, ite_true, ite_false, Bool.false_eq_true] <;> omega
  have ay : T.Y p ≤ a.y ∧ (a.y : ℤ) < T.Y p + p := by
    revert hpy
    cases a.u <;> simp only [EndsAt, ite_true, ite_false, Bool.false_eq_true] <;> omega
  have cx : T.X p ≤ b.x ∧ (b.x : ℤ) < T.X p + p := by
    revert hpx hL
    cases a.r <;> simp only [endsBefore, PassesEnd, ite_true, ite_false, Bool.false_eq_true,
      Nat.beq_eq, Nat.add_eq] <;> omega
  have cy : T.Y q ≤ a.y ∧ (a.y : ℤ) < T.Y q + q := by
    revert hqy hM
    cases b.u <;> simp only [endsBefore, PassesEnd, ite_true, ite_false, Bool.false_eq_true,
      Nat.beq_eq, Nat.add_eq] <;> omega
  obtain rfl : p = q := T.eq_of_meet hp hq (by omega) (by omega)
  revert hr hL hpx hqx
  cases a.r <;> cases b.r <;> simp [endsBefore, PassesEnd, EndsAt] <;> omega

/-- Rule 9: no tile passes the end of an edge at which a placed square stands. -/
theorem not_walls {s : State} (hT : T.Fits s) {v : Bool} {a : Corner} (ha : a ∈ s.cs) {q : Sq}
    (hq : q ∈ s.sq) {L c d : ℕ} (hw : (q.turn v).walls (a.turn v) L = true)
    (h : passes s.m s.sq v (a.turn v) L c = some d) : False := by
  obtain ⟨n, hn, hc⟩ := hT.cs a ha
  obtain ⟨p, hp, hpy, hpx⟩ := passes_spec hT (by rwa [a.turn_b]) ((T.turn_at v).2 hc) h
  obtain ⟨h₀, h₁, h₂⟩ := (hT.sq q hq).turn v
  rw [← T.turn_S v] at hp
  generalize T.turn v = T at *
  generalize a.turn v = a at *
  generalize q.turn v = q at *
  have hp1 := T.pos p hp
  have hq1 := T.pos q.s h₀
  simp only [Sq.walls, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq] at hw
  obtain ⟨⟨w₁, w₂⟩, w₃⟩ := hw
  have ay : T.Y p ≤ a.y ∧ (a.y : ℤ) < T.Y p + p := by
    revert hpy
    cases a.u <;> simp only [EndsAt, ite_true, ite_false, Bool.false_eq_true] <;> omega
  have key : (T.X p < q.x + q.s ∧ q.x < T.X p + p) ∧ (T.X p = q.x → p ≠ q.s) := by
    revert hpx w₁
    cases a.r <;> simp only [PassesEnd, ite_true, ite_false, Bool.false_eq_true, Nat.beq_eq,
      Nat.succ_eq_add_one] <;> omega
  obtain rfl : p = q.s := T.eq_of_meet hp h₀ (by omega) (by omega)
  exact key.2 h₁ rfl

/-- Rule 10: the tile on a free cell between a placed square and the tile at another corner. -/
theorem between_spec {s : State} (hT : T.Fits s) {v : Bool} {e d : Corner} {p : Sq}
    (he : e.b = s.m) (hp : p ∈ s.sq) (hd : d ∈ s.cs)
    (h : isBetween (e.turn v) (p.turn v) (d.turn v) = true)
    (free : (s.sq.all fun a => !a.has e.x e.y) = true) : ∃ n, e.b ≤ n ∧ T.At e n := by
  obtain ⟨k, hk, hc⟩ := hT.cs d hd
  obtain ⟨n, hn, hx, hy⟩ := T.cover e.x e.y
  have new : ∀ a ∈ s.sq, a.s ≠ n := by
    rintro a ha rfl
    have ha' := List.all_eq_true.1 free a ha
    obtain ⟨-, e₁, e₂⟩ := hT.sq a ha
    rw [Bool.not_eq_true', ← Bool.not_eq_true, has_iff] at ha'
    omega
  refine ⟨n, ?_, (T.turn_at v).1 ?_⟩
  · by_contra hlt
    obtain ⟨a, ha, e⟩ := hT.small n (T.pos n hn) (by omega)
    exact new a ha e
  have hxy : ((T.turn v).X n ≤ (e.turn v).x ∧ ((e.turn v).x : ℤ) < (T.turn v).X n + n) ∧
      ((T.turn v).Y n ≤ (e.turn v).y ∧ ((e.turn v).y : ℤ) < (T.turn v).Y n + n) := by
    cases v
    · exact ⟨hy, hx⟩
    · exact ⟨hx, hy⟩
  have hpn : (p.turn v).s ≠ n := by rw [p.turn_s]; exact new p hp
  obtain ⟨p₀, p₁, p₂⟩ := (hT.sq p hp).turn v
  replace hc := (T.turn_at v).2 hc
  rw [← d.turn_b v] at hk
  rw [← T.turn_S v] at hn
  generalize T.turn v = T at *
  generalize e.turn v = e at *
  generalize p.turn v = p at *
  generalize d.turn v = d at *
  obtain ⟨c₀, c₁, c₂⟩ := hc
  have hk1 := T.pos k c₀
  simp only [isBetween, Bool.and_eq_true] at h
  obtain ⟨⟨g₁, g₂⟩, g₃⟩ := h
  have g₂ := hit₁_spec g₂ c₁ hk
  have hkn : k ≠ n := by
    rintro rfl
    revert g₃ c₂
    cases e.u <;> cases d.u <;> simp [EndsAt] <;> omega
  have ap := T.apart p.s p₀ n hn hpn
  have ak := T.apart k c₀ n hn hkn
  rw [p₁, p₂] at ap
  refine ⟨hn, ?_, ?_⟩
  · revert g₁
    cases e.r <;> simp [has_iff, EndsAt] <;> omega
  · revert g₃ c₂
    cases e.u <;> cases d.u <;> simp [EndsAt] <;> omega

/-! ### All rules together -/

theorem Tiling.Fits.place {s : State} (hT : T.Fits s) {q : Sq} (hq : T.Has q) :
    T.Fits ⟨s.m, q :: s.sq, s.cs⟩ where
  small n h₁ h₂ := (hT.small n h₁ h₂).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  sq p hp := (List.mem_cons.1 hp).elim (fun h => h ▸ hq) (hT.sq p)
  cs := hT.cs

theorem Tiling.Fits.raise {s : State} (hT : T.Fits s) {a : Corner} {n i : ℕ} (hn : a.b ≤ n)
    (ha : T.At a n) (hne : n ≠ a.b) :
    T.Fits ⟨s.m, s.sq, put ⟨a.r, a.u, a.x, a.y, a.b + 1⟩ s.cs i⟩ where
  small := hT.small
  sq := hT.sq
  cs c hc := by
    rcases mem_put hc with rfl | hc
    · exact ⟨n, by simp only; omega, ha⟩
    · exact hT.cs c hc

theorem Tiling.Fits.corner {s : State} (hT : T.Fits s) {a : Corner} (ha : ∃ n, a.b ≤ n ∧ T.At a n) :
    T.Fits ⟨s.m, s.sq, a :: s.cs⟩ where
  small := hT.small
  sq := hT.sq
  cs c hc := (List.mem_cons.1 hc).elim (fun h => h ▸ ha) (hT.cs c)

theorem run_spec {H : List State} (hH : ∀ s ∈ H, Refuted K s) {f : ℕ} {s : State} {c d : ℕ}
    (h : run K H f s.m s.sq s.cs c = some d) : Refuted K s := by
  induction f generalizing s c d with
  | zero => simp [run] at h
  | succ f ih =>
    intro T hT
    simp only [run, readCorner, read_eq] at h
    split at h
    · obtain ⟨a, ha, h⟩ := withNth_eq h
      obtain ⟨q, hq, h⟩ := withNth_eq h
      obtain ⟨n, hn, hc⟩ := hT.cs a ha
      simp [not_blocked (hT.sq q hq) hn hc, guard] at h
    · obtain ⟨a, ha, h⟩ := withNth_eq h
      obtain ⟨b, hb, h⟩ := withNth_eq h
      obtain ⟨q, hq, h⟩ := withNth_eq h
      obtain ⟨n, hn, hc⟩ := hT.cs a ha
      obtain ⟨k, hk, hd⟩ := hT.cs b hb
      simp [not_clash (hT.sq q hq) hn hc hk hd, guard] at h
    · obtain ⟨a, ha, h⟩ := withNth_eq h
      obtain ⟨x, hx, h⟩ := low_eq h
      obtain ⟨y, hy, h⟩ := low_eq h
      obtain ⟨c', h₁, h₂⟩ := andThen_eq h
      rw [force_eq] at h₂
      obtain ⟨n, hn, hc⟩ := hT.cs a ha
      by_cases e : n = a.b
      · subst e
        exact ih (s := ⟨s.m, _, s.cs⟩) h₁ T (hT.place ⟨hc.1, hx _ hc.2.1, hy _ hc.2.2⟩)
      · exact ih (s := ⟨s.m, s.sq, _⟩) h₂ T (hT.raise hn hc e)
    · obtain ⟨a, ha, h⟩ := withNth_eq h
      obtain ⟨q, hq, h⟩ := withNth_eq h
      obtain ⟨g, h⟩ := guard_eq h
      rw [force_eq] at h
      obtain ⟨n, hn, hc⟩ := hT.cs a ha
      refine ih (s := ⟨s.m, s.sq, _⟩) h T (hT.raise hn hc ?_)
      rintro rfl
      simp [not_usedAway (hT.sq q hq) hc] at g
    · obtain ⟨q, hq, h⟩ := withNth_eq h
      obtain ⟨g, h⟩ := guard_eq h
      rw [force_eq] at h
      refine ih (s := ⟨s.m + 1, s.sq, s.cs⟩) h T ⟨fun n h₁ h₂ => ?_, hT.sq, hT.cs⟩
      by_cases e : n = s.m
      · exact ⟨q, hq, by simpa [e] using g⟩
      · exact hT.small n h₁ (by simp only at h₂; omega)
    · obtain ⟨q, hq, h⟩ := withNth_eq h
      obtain ⟨g, h⟩ := guard_eq h
      simp only [Bool.and_eq_true, Nat.ble_eq] at g
      rw [not_isApart hT hq g.1.1.1 g.1.1.2 g.1.2] at g
      simp at g
    · obtain ⟨g, h⟩ := guard_eq h
      simp only [Bool.and_eq_true, Nat.ble_eq] at g
      obtain ⟨R, c', hR, h⟩ := children_spec (P := fun q => ¬T.Has q)
        (fun q c d hd hq => ih (s := ⟨s.m, q :: s.sq, s.cs⟩) hd T (hT.place hq)) (by simp) h
      obtain ⟨n, h₁, h₂, ht⟩ := T.touch s.m g.1 g.2
      obtain ⟨q, hq, rfl⟩ := hT.small n h₁ h₂
      exact lines_spec hT hR (T.mem _ (by omega) g.2) (fun _ h => h) h q hq h₂ ht
    · obtain ⟨t, ht, h⟩ := withNth_eq h
      obtain ⟨g, -⟩ := guard_eq h
      exact hH t ht T (by simpa [of_decide_eq_true g] using hT)
    · obtain ⟨a, ha, h⟩ := withNth_eq h
      obtain ⟨b, hb, h⟩ := withNth_eq h
      obtain ⟨g, h⟩ := guard_eq h
      rw [Bool.and_eq_true] at g
      obtain ⟨c', h₁, h⟩ := andThen_eq h
      obtain ⟨g', h₂⟩ := guard_eq h
      exact not_vertex hT ha hb g.1 g.2 g' h₁ h₂
    · obtain ⟨a, ha, h⟩ := withNth_eq h
      obtain ⟨q, hq, h⟩ := withNth_eq h
      obtain ⟨g, h⟩ := guard_eq h
      exact not_walls hT ha hq g h
    · obtain ⟨p, hp, h⟩ := withNth_eq h
      obtain ⟨d, hd, h⟩ := withNth_eq h
      obtain ⟨g, h⟩ := guard_eq h
      rw [Bool.and_eq_true] at g
      exact ih (s := ⟨s.m, s.sq, _ :: s.cs⟩) h T (hT.corner (between_spec hT rfl hp hd g.1 g.2))
    · obtain ⟨p, hp, h⟩ := withNth_eq h
      obtain ⟨q, hq, h⟩ := withNth_eq h
      obtain ⟨g, h⟩ := guard_eq h
      exact ih (s := ⟨s.m, s.sq, _ :: s.cs⟩) h T (hT.corner (corner_spec hT hp hq g))
    · simp at h

/-- A state with an accepted certificate is refuted, if the states in `H` are. -/
theorem refuted_of_run {H : List State} {f m : ℕ} {sq : List Sq} {cs : List Corner} {c d : ℕ}
    (h : run K H f m sq cs c = some d) (hH : ∀ s ∈ H, Refuted K s) : Refuted K ⟨m, sq, cs⟩ :=
  run_spec hH (s := ⟨m, sq, cs⟩) h

end ConnectedSquares
