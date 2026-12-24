module

public import MoreTilings.Pattern
public import SquareTilings.Tools
import Mathlib.Tactic

/-!
# Surfaces without fault lines

`exists_tiling` tiles every surface glued from `k` squares of side `L ≥ C k^(25/24)` by different
squares without a fault line. `Sizes` chooses different sides for the placed squares,
`Sizes.piece` puts the pattern of `Pattern.lean` on every face, and `Sizes.tiling` combines it
with fillings of the remaining rectangles.
-/

@[expose] public section

namespace MoreTilings
open Finset SquareTilings

variable {F : Type}

/-- Sizes of the placed squares: `a` inside the faces, `len` across the edges. For each glued
pair of sides, `rep` chooses one of them. -/
structure Sizes (G : Gluing F) (L : ℕ) where
  a : F × Fin 5 → ℕ
  len : F × Side → ℕ
  rep : F × Side → Bool
  a_inj : Function.Injective a
  a_near : ∀ i, 2000 * a i + 8 ≤ 401 * L ∧ L ≤ 5 * a i + 4
  len_other : ∀ e, len (G.other e) = len e
  len_inj : ∀ e e', len e = len e' → e' = e ∨ e' = G.other e
  len_near : ∀ e, 2000 * len e + 2000 ≤ 241 * L ∧ 12 * L ≤ 100 * len e + 99
  rep_other : ∀ e, rep (G.other e) = !rep e
  large : 20000 ≤ L

namespace Sizes
variable {G : Gluing F} {L : ℕ} (s : Sizes G L)

/-- Depth of the half at side `e`. -/
def dep (e : F × Side) : ℕ := if s.rep e then s.len e / 2 else s.len e - s.len e / 2

/-- Position along the side `e` of the square across it. -/
def pos (e : F × Side) : ℕ :=
  if s.rep e then (L - s.len e) / 2
  else if G.rev e then L - (L - s.len e) / 2 - s.len e else (L - s.len e) / 2

/-- The vertical lines on the face `f`. -/
def X (f : F) : Fin 18 → ℕ :=
  ![0, L, 4 * L / 100, 4 * L / 100 + s.a (f, 0), 22 * L / 100, 22 * L / 100 + s.a (f, 1),
    40 * L / 100, 40 * L / 100 + s.a (f, 2), 58 * L / 100, 58 * L / 100 + s.a (f, 3),
    76 * L / 100, 76 * L / 100 + s.a (f, 4), s.dep (f, .left), L - s.dep (f, .right),
    s.pos (f, .bottom), s.pos (f, .bottom) + s.len (f, .bottom),
    s.pos (f, .top), s.pos (f, .top) + s.len (f, .top)]

/-- The horizontal lines on the face `f`. -/
def Y (f : F) : Fin 18 → ℕ :=
  ![0, L, 22 * L / 100, 22 * L / 100 + s.a (f, 0), 76 * L / 100, 76 * L / 100 + s.a (f, 1),
    40 * L / 100, 40 * L / 100 + s.a (f, 2), 4 * L / 100, 4 * L / 100 + s.a (f, 3),
    58 * L / 100, 58 * L / 100 + s.a (f, 4), s.dep (f, .bottom), L - s.dep (f, .top),
    s.pos (f, .left), s.pos (f, .left) + s.len (f, .left),
    s.pos (f, .right), s.pos (f, .right) + s.len (f, .right)]

theorem dep_near (e : F × Side) : s.len e ≤ 2 * s.dep e + 1 ∧ 2 * s.dep e ≤ s.len e + 1 := by
  unfold dep; split <;> omega

theorem pos_near (e : F × Side) :
    L ≤ 2 * s.pos e + s.len e + 1 ∧ 2 * s.pos e + s.len e ≤ L + 1 := by
  have := s.len_near e
  unfold pos; split_ifs <;> omega

theorem near_X (f : F) : Near L nomX (s.X f) := by
  have hL := s.large
  have a0 := s.a_near (f, 0)
  have a1 := s.a_near (f, 1)
  have a2 := s.a_near (f, 2)
  have a3 := s.a_near (f, 3)
  have a4 := s.a_near (f, 4)
  have l1 := s.len_near (f, .left)
  have l2 := s.len_near (f, .right)
  have l3 := s.len_near (f, .bottom)
  have l4 := s.len_near (f, .top)
  have d1 := s.dep_near (f, .left)
  have d2 := s.dep_near (f, .right)
  have p3 := s.pos_near (f, .bottom)
  have p4 := s.pos_near (f, .top)
  intro i
  fin_cases i <;> simp only [X, nomX, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> omega

theorem near_Y (f : F) : Near L nomY (s.Y f) := by
  have hL := s.large
  have a0 := s.a_near (f, 0)
  have a1 := s.a_near (f, 1)
  have a2 := s.a_near (f, 2)
  have a3 := s.a_near (f, 3)
  have a4 := s.a_near (f, 4)
  have l1 := s.len_near (f, .left)
  have l2 := s.len_near (f, .right)
  have l3 := s.len_near (f, .bottom)
  have l4 := s.len_near (f, .top)
  have d3 := s.dep_near (f, .bottom)
  have d4 := s.dep_near (f, .top)
  have p1 := s.pos_near (f, .left)
  have p2 := s.pos_near (f, .right)
  intro i
  fin_cases i <;> simp only [Y, nomY, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> omega

/-- The piece `k` of the face `f`. -/
def piece (f : F) (k : Piece) : Rect := box (s.X f) (s.Y f) (pieceLines k)

theorem piece_inner (f : F) (i : Fin 5) : s.piece f (.inl i) =
    ⟨s.X f (innerLines i).a, s.Y f (innerLines i).b, s.a (f, i), s.a (f, i)⟩ := by
  fin_cases i <;> simp [piece, box, pieceLines, innerLines, X, Y]

theorem piece_side (f : F) (t : Side) : s.piece f (.inr (.inl t)) =
    strip L t (s.pos (f, t)) (s.len (f, t)) (s.dep (f, t)) := by
  have h1 := s.len_near (f, t)
  have h2 := s.dep_near (f, t)
  have h3 : L - (L - s.dep (f, t)) = s.dep (f, t) := by omega
  cases t <;> simp [piece, box, pieceLines, sideLines, X, Y, strip, h3]

/-- Position of the square across the edge at `e`, seen from the chosen side. -/
def across (e : F × Side) : Place F :=
  if s.rep e then .across e (s.pos e) (s.dep e)
  else .across (G.other e) (s.pos (G.other e)) (s.dep (G.other e))

theorem across_other (e : F × Side) : s.across (G.other e) = s.across e := by
  unfold across
  rw [s.rep_other, G.other_other]
  cases s.rep e <;> simp

/-- The square across an edge consists of the two halves at its sides. -/
theorem parts_across (e : F × Side) : G.parts L (s.len e) (s.across e) =
    {(e.1, s.piece e.1 (.inr (.inl e.2))),
      ((G.other e).1, s.piece (G.other e).1 (.inr (.inl (G.other e).2)))} := by
  have key (e : F × Side) (he : s.rep e = true) : G.parts L (s.len e) (s.across e) =
      {(e.1, s.piece e.1 (.inr (.inl e.2))),
        ((G.other e).1, s.piece (G.other e).1 (.inr (.inl (G.other e).2)))} := by
    have hp : s.pos (G.other e) = if G.rev e then L - s.pos e - s.len e else s.pos e := by
      simp [pos, s.rep_other, he, G.rev_other, s.len_other]
    have hd : s.dep (G.other e) = s.len e - s.dep e := by
      simp [dep, s.rep_other, he, s.len_other]
    rw [piece_side, piece_side, across, ite_eq_left he]
    simp only [Gluing.parts, Prod.mk.eta, s.len_other, hp, hd]
  by_cases he : s.rep e = true
  · exact key e he
  · have h := key (G.other e) (by rw [s.rep_other]; simpa using he)
    rw [s.len_other, across_other, G.other_other] at h
    rw [h, Set.pair_comm]

end Sizes

/-- Sizes that are different for different squares exist as soon as `L` is large. -/
theorem exists_sizes [Fintype F] (G : Gluing F) {L : ℕ}
    (hL : 20000 * Fintype.card F + 20000 ≤ L) : Nonempty (Sizes G L) := by
  let e₁ : F × Fin 5 ≃ Fin (Fintype.card F * 5) :=
    (Fintype.equivFin (F × Fin 5)).trans (finCongr (by simp))
  let e₂ : F × Side ≃ Fin (Fintype.card F * 4) :=
    (Fintype.equivFin (F × Side)).trans (finCongr (by
      rw [Fintype.card_prod, show Fintype.card Side = 4 from rfl]))
  have h₁ (i) := (e₁ i).isLt
  have h₂ (i) := (e₂ i).isLt
  have ne (e : F × Side) : (e₂ e).val ≠ (e₂ (G.other e)).val := fun h =>
    G.other_ne e (e₂.injective (Fin.ext h)).symm
  refine ⟨{
    a := fun i => L / 5 + (e₁ i).val
    len := fun e => 12 * L / 100 + min (e₂ e).val (e₂ (G.other e)).val
    rep := fun e => decide ((e₂ e).val < (e₂ (G.other e)).val)
    a_inj := fun i j h => e₁.injective (Fin.ext (Nat.add_left_cancel h))
    a_near := fun i => by have := h₁ i; omega
    len_other := fun e => by rw [G.other_other, min_comm]
    len_inj := ?_
    len_near := fun e => by have := h₂ e; omega
    rep_other := ?_
    large := by omega }⟩
  · intro e e' h
    have h : min (e₂ e).val (e₂ (G.other e)).val = min (e₂ e').val (e₂ (G.other e')).val :=
      Nat.add_left_cancel h
    have inj {i j : F × Side} (h : (e₂ i).val = (e₂ j).val) : i = j := e₂.injective (Fin.ext h)
    rcases min_choice (e₂ e).val (e₂ (G.other e)).val with h1 | h1 <;>
      rcases min_choice (e₂ e').val (e₂ (G.other e')).val with h2 | h2 <;> rw [h1, h2] at h
    · exact Or.inl (inj h).symm
    · exact Or.inr (by rw [inj h, G.other_other])
    · exact Or.inr (inj h).symm
    · have := congrArg G.other (inj h)
      rw [G.other_other, G.other_other] at this
      exact Or.inl this.symm
  · intro e
    have := ne e
    simp only [G.other_other]
    rw [← decide_not, decide_eq_decide]
    omega

/-- **Tiling from sizes.** If the remaining rectangles are tiled by different squares that are
smaller than the placed ones, the surface is tiled without fault lines. -/
theorem Sizes.tiling [Fintype F] [Nonempty F] {G : Gluing F} {L : ℕ} (s : Sizes G L)
    {T : F × Fin restLines.length → Finset ℕ}
    (hT : ∀ i, TilesRect (s.piece i.1 (.inr (.inr i.2))).w (s.piece i.1 (.inr (.inr i.2))).h (T i))
    (hsmall : ∀ i, ∀ n ∈ T i, 100 * n ≤ L) (hd : ∀ i j n, n ∈ T i → n ∈ T j → i = j) :
    ∃ (S : Finset ℕ) (place : ℕ → Place F), G.IsTiling L S place ∧ G.NoFaultLine L S place := by
  classical
  have hL := s.large
  choose x₀ y₀ hb hc using hT
  -- the rectangles covered by the tiles: squares in a face, halves at a side, filling squares
  let Atom : Type := (F × Fin 5) ⊕ (F × Side) ⊕ (Σ i : F × Fin restLines.length, ↥(T i))
  let name : Atom → ℕ := Sum.elim s.a (Sum.elim s.len fun q => q.2.val)
  let face : Atom → F := Sum.elim Prod.fst (Sum.elim Prod.fst fun q => q.1.1)
  let small (q : Σ i : F × Fin restLines.length, ↥(T i)) : Rect :=
    ⟨(s.piece q.1.1 (.inr (.inr q.1.2))).x + x₀ q.1 q.2.val,
      (s.piece q.1.1 (.inr (.inr q.1.2))).y + y₀ q.1 q.2.val, q.2.val, q.2.val⟩
  let rect : Atom → Rect := Sum.elim (fun i => s.piece i.1 (.inl i.2))
    (Sum.elim (fun e => s.piece e.1 (.inr (.inl e.2))) small)
  let loc : Atom → Place F := Sum.elim
    (fun i => .inside i.1 (s.X i.1 (innerLines i.2).a) (s.Y i.1 (innerLines i.2).b))
    (Sum.elim s.across fun q => .inside q.1.1 (small q).x (small q).y)
  have loc_name (a a' : Atom) (h : name a = name a') : loc a = loc a' := by
    rcases a with i | e | ⟨i, n, hn⟩ <;> rcases a' with i' | e' | ⟨i', n', hn'⟩ <;>
      simp only [name, Sum.elim_inl, Sum.elim_inr] at h
    · rw [s.a_inj h]
    · have := s.a_near i; have := s.len_near e'; omega
    · have := s.a_near i; have := hsmall i' n' hn'; omega
    · have := s.a_near i'; have := s.len_near e; omega
    · simp only [loc, Sum.elim_inl, Sum.elim_inr]
      rcases s.len_inj e e' h with rfl | rfl
      · rfl
      · exact (s.across_other e).symm
    · have := s.len_near e; have := hsmall i' n' hn'; omega
    · have := s.a_near i'; have := hsmall i n hn; omega
    · have := s.len_near e'; have := hsmall i n hn; omega
    · subst h
      obtain rfl := hd i i' n hn hn'
      rfl
  -- the parts of the tile of `a` are the rectangles of the atoms with the same name
  have parts_iff (a : Atom) (f : F) (r : Rect) : (f, r) ∈ G.parts L (name a) (loc a) ↔
      ∃ a', name a' = name a ∧ loc a' = loc a ∧ face a' = f ∧ rect a' = r := by
    rcases a with i | e | q
    · have h : G.parts L (name (.inl i)) (loc (.inl i)) = {(face (.inl i), rect (.inl i))} := by
        simp only [name, loc, face, rect, Sum.elim_inl, s.piece_inner]
        rfl
      rw [h, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨_, rfl, rfl, rfl, rfl⟩
      · rintro ⟨i' | e' | ⟨i', n', hn'⟩, h1, -, rfl, rfl⟩ <;>
          simp only [name, Sum.elim_inl, Sum.elim_inr] at h1
        · rw [s.a_inj h1]; exact ⟨rfl, rfl⟩
        · have := s.a_near i; have := s.len_near e'; omega
        · have := s.a_near i; have := hsmall i' n' hn'; omega
    · have h : G.parts L (name (.inr (.inl e))) (loc (.inr (.inl e))) =
          {(face (.inr (.inl e)), rect (.inr (.inl e))),
            (face (.inr (.inl (G.other e))), rect (.inr (.inl (G.other e))))} := s.parts_across e
      rw [h, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨_, rfl, rfl, rfl, rfl⟩
        · exact ⟨.inr (.inl (G.other e)), s.len_other e, s.across_other e, rfl, rfl⟩
      · rintro ⟨i' | e' | ⟨i', n', hn'⟩, h1, -, rfl, rfl⟩ <;>
          simp only [name, Sum.elim_inl, Sum.elim_inr] at h1
        · have := s.a_near i'; have := s.len_near e; omega
        · rcases s.len_inj e e' h1.symm with rfl | rfl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · have := s.len_near e; have := hsmall i' n' hn'; omega
    · have h : G.parts L (name (.inr (.inr q))) (loc (.inr (.inr q))) =
          {(face (.inr (.inr q)), rect (.inr (.inr q)))} := rfl
      rw [h, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨_, rfl, rfl, rfl, rfl⟩
      · obtain ⟨i, n, hn⟩ := q
        rintro ⟨i' | e' | ⟨i', n', hn'⟩, h1, -, rfl, rfl⟩ <;>
          simp only [name, Sum.elim_inl, Sum.elim_inr] at h1
        · have := s.a_near i'; have := hsmall i n hn; omega
        · have := s.len_near e'; have := hsmall i n hn; omega
        · subst h1
          obtain rfl := hd i i' n' hn hn'
          exact ⟨rfl, rfl⟩
  -- every cell lies in exactly one of these rectangles
  have cover (f : F) (u v : ℕ) (hu : u < L) (hv : v < L) :
      ∃! a, face a = f ∧ (rect a).Contains u v := by
    obtain ⟨k, hk, huniq⟩ := pattern_tiles (s.near_X f) (s.near_Y f) rfl rfl rfl rfl hu hv
    have inPiece (q : Σ i : F × Fin restLines.length, ↥(T i)) (h : (small q).Contains u v) :
        (s.piece q.1.1 (.inr (.inr q.1.2))).Contains u v := by
      have := hb q.1 q.2.val q.2.property
      simp only [small, Rect.Contains] at h ⊢
      omega
    rcases k with i | t | j
    · refine ⟨.inl (f, i), ⟨rfl, hk⟩, ?_⟩
      rintro (⟨f', i'⟩ | ⟨f', t'⟩ | q) ⟨h1, h2⟩
      · obtain rfl : f' = f := h1
        cases huniq (.inl i') h2
        rfl
      · obtain rfl : f' = f := h1
        cases huniq (.inr (.inl t')) h2
      · obtain rfl : q.1.1 = f := h1
        cases huniq (.inr (.inr q.1.2)) (inPiece q h2)
    · refine ⟨.inr (.inl (f, t)), ⟨rfl, hk⟩, ?_⟩
      rintro (⟨f', i'⟩ | ⟨f', t'⟩ | q) ⟨h1, h2⟩
      · obtain rfl : f' = f := h1
        cases huniq (.inl i') h2
      · obtain rfl : f' = f := h1
        cases huniq (.inr (.inl t')) h2
        rfl
      · obtain rfl : q.1.1 = f := h1
        cases huniq (.inr (.inr q.1.2)) (inPiece q h2)
    · have hk' : (s.piece f (.inr (.inr j))).Contains u v := hk
      unfold Rect.Contains at hk'
      obtain ⟨n, ⟨hn, hcov⟩, hnu⟩ := hc (f, j) (u - (s.piece f (.inr (.inr j))).x)
        (v - (s.piece f (.inr (.inr j))).y) (by dsimp only; omega) (by dsimp only; omega)
      refine ⟨.inr (.inr ⟨(f, j), n, hn⟩), ⟨rfl, ?_⟩, ?_⟩
      · change (small ⟨(f, j), n, hn⟩).Contains u v
        unfold Covers at hcov
        simp only [small, Rect.Contains]
        omega
      · rintro (⟨f', i'⟩ | ⟨f', t'⟩ | q) ⟨h1, h2⟩
        · obtain rfl : f' = f := h1
          cases huniq (.inl i') h2
        · obtain rfl : f' = f := h1
          cases huniq (.inr (.inl t')) h2
        · have h2 : (small q).Contains u v := h2
          have h3 := inPiece q h2
          obtain ⟨⟨f', j'⟩, n', hn'⟩ := q
          obtain rfl : f' = f := h1
          cases huniq (.inr (.inr j')) h3
          obtain rfl : n' = n := hnu n' ⟨hn', by
            simp only [small, Rect.Contains] at h2
            unfold Covers
            omega⟩
          rfl
  let S : Finset ℕ := univ.image name
  have memS (n : ℕ) : n ∈ S ↔ ∃ a, name a = n := by simp [S]
  let place (n : ℕ) : Place F :=
    if h : ∃ a, name a = n then loc h.choose else .inside (Classical.arbitrary F) 0 0
  have hplace (a : Atom) : place (name a) = loc a := by
    have h : ∃ a', name a' = name a := ⟨a, rfl⟩
    simp only [place, h, dite_true]
    exact loc_name _ _ h.choose_spec
  refine ⟨S, place, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    obtain ⟨a, rfl⟩ := (memS n).1 hn
    rw [hplace]
    rcases a with ⟨f, i⟩ | e | ⟨i, n, hnT⟩
    · have h1 := s.a_near (f, i)
      refine ⟨by change 1 ≤ s.a (f, i); omega, ?_⟩
      have h2 := s.near_X f (innerLines i).a
      have h3 := s.near_Y f (innerLines i).b
      have h4 : ∀ i, nomX (innerLines i).a ≤ 76 ∧ nomY (innerLines i).b ≤ 76 := by decide
      have h5 := Nat.mul_le_mul_right L (h4 i).1
      have h6 := Nat.mul_le_mul_right L (h4 i).2
      change s.X f (innerLines i).a + s.a (f, i) ≤ L ∧ s.Y f (innerLines i).b + s.a (f, i) ≤ L
      rw [Nat.mul_assoc] at h2 h3
      omega
    · have fits (e : F × Side) : s.pos e + s.len e ≤ L ∧ 0 < s.dep e ∧ s.dep e < s.len e := by
        have h1 := s.len_near e
        have h2 := s.pos_near e
        have h3 := s.dep_near e
        omega
      have h1 := s.len_near e
      refine ⟨by change 1 ≤ s.len e; omega, ?_⟩
      change (s.across e).Fits L (s.len e)
      unfold Sizes.across
      split
      · exact fits e
      · exact s.len_other e ▸ fits (G.other e)
    · have h1 := hb i n hnT
      have h2 := box_size (s.near_X i.1) (s.near_Y i.1) (.inr (.inr i.2))
      have h3 := right_le (s.near_X i.1) (s.near_Y i.1) rfl rfl (.inr (.inr i.2))
      refine ⟨h1.1, ?_⟩
      change (s.piece i.1 (.inr (.inr i.2))).x + x₀ i n + n ≤ L ∧
        (s.piece i.1 (.inr (.inr i.2))).y + y₀ i n + n ≤ L
      unfold Sizes.piece at h1 ⊢
      omega
  · intro f u v hu hv
    obtain ⟨a, ⟨h1, h2⟩, huniq⟩ := cover f u v hu hv
    refine ⟨(name a, rect a), ⟨(memS _).2 ⟨a, rfl⟩, ?_, h2⟩, ?_⟩
    · dsimp only
      rw [hplace]
      exact (parts_iff a f _).2 ⟨a, rfl, rfl, h1, rfl⟩
    · rintro ⟨n, r⟩ ⟨hn, hr, hcr⟩
      obtain ⟨a', rfl⟩ := (memS n).1 hn
      dsimp only at hr hcr
      rw [hplace] at hr
      obtain ⟨b, hb1, -, hb2, rfl⟩ := (parts_iff a' f r).1 hr
      rw [← huniq b ⟨hb2, hcr⟩, hb1]
  · intro e
    refine ⟨s.len e, (memS _).2 ⟨.inr (.inl e), rfl⟩, ?_⟩
    rw [show place (s.len e) = s.across e from hplace (.inr (.inl e))]
    unfold Sizes.across
    split
    · exact ⟨_, _, Or.inl rfl⟩
    · exact ⟨_, _, Or.inr rfl⟩
  · intro f t h0 ht
    -- the atom of a placed piece
    let atom : Fin 5 ⊕ Side → Atom := Sum.elim (fun i => .inl (f, i)) fun t => .inr (.inl (f, t))
    have hatom (k : Fin 5 ⊕ Side) : rect (atom k) = box (s.X f) (s.Y f) (placedLines k) := by
      rcases k with i | t <;> rfl
    have hpart (k : Fin 5 ⊕ Side) : name (atom k) ∈ S ∧
        (f, box (s.X f) (s.Y f) (placedLines k)) ∈ G.parts L (name (atom k))
          (place (name (atom k))) := by
      refine ⟨(memS _).2 ⟨_, rfl⟩, ?_⟩
      rw [hplace]
      exact (parts_iff _ f _).2 ⟨atom k, rfl, rfl, by rcases k with i | t <;> rfl, hatom k⟩
    obtain ⟨⟨k, h1, h2⟩, ⟨k', h3, h4⟩⟩ := no_line (by omega) (s.near_X f) (s.near_Y f)
      rfl rfl rfl rfl h0 ht
    refine ⟨⟨_, (hpart k).1, _, (hpart k).2, h1, ?_⟩, ⟨_, (hpart k').1, _, (hpart k').2, h3, ?_⟩⟩
    · simp only [box]; omega
    · simp only [box]; omega

/-- The lower bound on `L` leaves room for all squares of the filling lemma. -/
theorem surface_room {k L : ℕ} {C : ℝ} (hk : 1 ≤ k) (M : ℕ)
    (hC : (40000 + 16 * (M + 1) ^ 2 : ℝ) ≤ C)
    (h : C * (k : ℝ) ^ ((25 : ℝ) / 24) ≤ L) :
    20000 * k + 20000 ≤ L ∧ (M * k) ^ 25 ≤ (L / 15) ^ 24 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let t : ℝ := (k : ℝ) ^ ((25 : ℝ) / 24)
  have ht : (k : ℝ) ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 : ℝ) ≤ 25 / 24)
  have ht24 : t ^ 24 = (k : ℝ) ^ 25 := by
    simp only [t]
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((25 : ℝ) / 24)), ← Real.rpow_mul (by positivity),
      show (25 : ℝ) / 24 * ((24 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : (40000 + 16 * (M + 1) ^ 2 : ℝ) * t ≤ L :=
    (mul_le_mul_of_nonneg_right hC (by positivity)).trans h
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h2 : 0 ≤ (16 * (M + 1) ^ 2 : ℝ) * t := by positivity
  have h3 : 20000 * k + 20000 ≤ L := by
    have : (20000 * k + 20000 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  refine ⟨h3, ?_⟩
  have h4 : ((M : ℝ) + 1) ^ 2 * t ≤ ((L / 15 : ℕ) : ℝ) := by
    have h5 : (L : ℝ) ≤ 16 * ((L / 15 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : L ≤ 16 * (L / 15))
    linarith
  have h6 : ((M * k : ℕ) : ℝ) ^ 25 ≤ ((L / 15 : ℕ) : ℝ) ^ 24 := by
    calc
      ((M * k : ℕ) : ℝ) ^ 25 = (M : ℝ) ^ 25 * (k : ℝ) ^ 25 := by push_cast; ring
      _ ≤ ((M : ℝ) + 1) ^ 48 * (k : ℝ) ^ 25 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (pow_le_pow_left₀ hM (by linarith) 25).trans
          (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = (((M : ℝ) + 1) ^ 2 * t) ^ 24 := by rw [mul_pow, ht24, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h4 24
  exact_mod_cast h6

/-- **Theorem S.** There is one constant `C` for all surfaces: a surface glued from `k` squares
of side `L ≥ C k^(25/24)` can be tiled by different squares without a fault line. -/
theorem exists_tiling : ∃ C : ℝ, 0 < C ∧ ∀ {F : Type} [Fintype F] [Nonempty F] (G : Gluing F)
    (L : ℕ), C * (Fintype.card F : ℝ) ^ ((25 : ℝ) / 24) ≤ L →
    ∃ (S : Finset ℕ) (place : ℕ → Place F), G.IsTiling L S place ∧ G.NoFaultLine L S place := by
  classical
  obtain ⟨N₀, H⟩ := avoiding
  let M : ℕ := 16 * restLines.length
  let C : ℝ := 40000 + 16 * (M + 1) ^ 2 + 16 * N₀
  refine ⟨C, by positivity, ?_⟩
  intro F _ _ G L h
  have hk : 1 ≤ Fintype.card F := Fintype.card_pos
  obtain ⟨h1, h2⟩ := surface_room hk M (C := C)
    (by simp only [C]; linarith [show (0 : ℝ) ≤ N₀ from Nat.cast_nonneg _]) h
  have hN₀ : 16 * N₀ ≤ L := by
    have h3 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((25 : ℝ) / 24) :=
      Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
    have h4 : C ≤ L := (le_mul_of_one_le_right (by positivity) h3).trans h
    have h5 : (16 * N₀ : ℝ) ≤ L := by
      have : (0 : ℝ) ≤ 40000 + 16 * ((M : ℝ) + 1) ^ 2 := by positivity
      simp only [C] at h4
      linarith
    exact_mod_cast h5
  obtain ⟨s⟩ := exists_sizes G h1
  obtain ⟨T, t1, t2, -, t3⟩ := H (L / 15) (by omega)
    (fun i : F × Fin restLines.length => (s.piece i.1 (.inr (.inr i.2))).w)
    (fun i => (s.piece i.1 (.inr (.inr i.2))).h) ∅ (by
      intro i
      have := box_size (s.near_X i.1) (s.near_Y i.1) (.inr (.inr i.2))
      dsimp only [Sizes.piece]
      omega) (by
      have h3 := budget (by omega) h2
      rw [card_empty, Nat.cast_zero, zero_add, Fintype.card_prod, Fintype.card_fin]
      refine le_trans (le_of_eq ?_) h3
      simp only [M]
      push_cast
      ring)
  exact s.tiling t1 (fun i n hn => by have := (t2 i n hn).2.2; omega) t3

end MoreTilings
