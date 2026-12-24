module

public import SquareTilings.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
-- a copy of the proof of github.com/Sinity/consecutive-squares, see NOTICE
import all ConsecutiveSquares

/-!
# The filling lemma (Lemma 1)

Many rectangles of comparable size are tiled at once by squares of pairwise
different sides, none of them in a given finite set `X`. The number theory is in
`ConsecutiveSquares`, whose cell lemma fills one rectangle and avoids given sides;
here the rectangles are filled one after another. `stage` adds prescribed squares
in the middle of chosen cells. Other files use only `avoiding` and `stage`.
-/

namespace SquareTilings
open Finset Consecutive

/-! ### From signed corners to unit cells -/

/-- `Squares` in `ConsecutiveSquares` is an identity between signed corners; it gives
a tiling in the sense of unit cells. -/
theorem tilesRect_of_squares {w h : ℕ} {S : Finset ℕ}
    (R : Squares w h (fun s : ↥S => s.val)) : TilesRect w h S := by
  classical
  obtain ⟨hp, x, y, H⟩ := R
  have hb (s : ↥S) := H.bounds s (hp s) (hp s)
  dsimp only at hb
  have key (n : ℕ) (hn : n ∈ S) (u v : ℕ) :
      Covers (x ⟨n, hn⟩).toNat (y ⟨n, hn⟩).toNat n u v ↔
        CellIn u v (x ⟨n, hn⟩) (y ⟨n, hn⟩) n n := by
    have := hb ⟨n, hn⟩
    dsimp only at this
    unfold Covers CellIn
    omega
  refine ⟨fun n => if hn : n ∈ S then (x ⟨n, hn⟩).toNat else 0,
    fun n => if hn : n ∈ S then (y ⟨n, hn⟩).toNat else 0, ?_, ?_⟩
  · intro n hn
    have h1 := hb ⟨n, hn⟩
    have h2 := hp ⟨n, hn⟩
    dsimp only at h1 h2
    simp only [hn, dite_true]
    omega
  · intro u v hu hv
    have hc := H.cells u v
    have hin : CellIn (u : ℤ) v 0 0 w h := by unfold CellIn; omega
    rw [ite_eq_left hin] at hc
    obtain ⟨s, hs⟩ : ∃ s : ↥S, CellIn (u : ℤ) v (x s) (y s) s.val s.val := by
      by_contra! hno
      have : (∑ i : ↥S, if CellIn (u : ℤ) v (x i) (y i) i.val i.val then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => ite_eq_right (hno i)
      rw [this] at hc
      exact absurd hc (by norm_num)
    refine ⟨s.val, ⟨s.property, ?_⟩, ?_⟩
    · simp only [s.property, dite_true]
      exact (key s.val s.property u v).2 hs
    · rintro n ⟨hn, hcov⟩
      simp only [hn, dite_true] at hcov
      have h' := (key n hn u v).1 hcov
      exact congrArg Subtype.val (H.unique (i := ⟨n, hn⟩) (j := s) h' hs)

/-! ### Real powers -/

/-- The bound on forbidden sides, in the integer form of the cell lemma. -/
theorem pow_of_le_rpow {a N : ℕ} (h : (a : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100)) :
    a ^ 100 ≤ N ^ 97 := by
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg a) h 100
  rw [← Real.rpow_natCast ((N : ℝ) ^ ((97 : ℝ) / 100)), ← Real.rpow_mul (Nat.cast_nonneg N)] at h1
  rw [show (97 : ℝ) / 100 * ((100 : ℕ) : ℝ) = ((97 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h1
  exact_mod_cast h1

/-- The bound on the number of squares in one rectangle, in real form. -/
theorem le_rpow_of_pow {a N : ℕ} (h : a ^ 100 ≤ 4 ^ 200 * N) :
    (a : ℝ) ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 100) := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg a) (by positivity) (by norm_num : 100 ≠ 0)).1 ?_
  rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 100)), ← Real.rpow_mul hN,
    show (1 : ℝ) / 100 * ((100 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
    show (16 : ℝ) ^ 100 = 4 ^ 200 by norm_num]
  exact_mod_cast h

/-! ### Filling the rectangles one after another -/

/-- `avoiding` in terms of the predicate `Squares` of `ConsecutiveSquares`. -/
theorem avoiding_squares : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [Fintype ι] (w h : ι → ℕ)
    (X : Finset ℕ), (∀ i, N ≤ 4 * w i ∧ w i ≤ 4 * N ∧ N ≤ 4 * h i ∧ h i ≤ 4 * N) →
    (X.card : ℝ) + 16 * Fintype.card ι * (N : ℝ) ^ ((1 : ℝ) / 100)
      ≤ (N : ℝ) ^ ((97 : ℝ) / 100) →
    ∃ S : ι → Finset ℕ, (∀ i, Squares (w i) (h i) (fun s : ↥(S i) => s.val)) ∧
      (∀ i, ∀ x ∈ S i, x ∉ X ∧ N ^ 995 ≤ x ^ 1000 ∧ 8 * x ≤ N) ∧
      (∀ i, ((S i).card : ℝ) ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 100)) ∧
      (∀ i j x, x ∈ S i → x ∈ S j → i = j) := by
  classical
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.1 (eventually_refinements terminalPalette)
  obtain ⟨p, hpP, hp⟩ := Nat.exists_infinite_primes P
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, 1000 ≤ m ∧ 4 * 4 ^ 2 ≤ m := ⟨1000, le_rfl, by norm_num⟩
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1
    (weighted_cell_of_masks eventually_masks hp.pos (hP p hpP hp) 4 m (by norm_num) hm hm')
  refine ⟨max 1 (a ^ (1001 * m)), ?_⟩
  intro N hN ι _ w h X hw hX
  obtain ⟨hN1, hscale⟩ := max_le_iff.mp hN
  obtain ⟨z, hz, hl, hu⟩ := outer_scale (n := 1001 * m) (by omega) hscale
  have hcell := ha z hz
  have hcard {i : ι} {T : Finset ℕ} (hT : OuterTile p 4 N (w i) (h i) T) :
      (T.card : ℝ) ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 100) :=
    le_rpow_of_pow (hT.card_bound hN1 (hw i).2.1 (hw i).2.2.2)
  have build (I : Finset ι) : ∃ S : ι → Finset ℕ,
      (∀ i ∈ I, OuterTile p 4 N (w i) (h i) (S i) ∧ ∀ x ∈ S i, x ∉ X) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∀ x, x ∈ S i → x ∈ S j → i = j := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp⟩
    | @insert b I hb ih =>
      obtain ⟨S, hs, hsep⟩ := ih
      let U := (X.filter fun x => 0 < x ∧ x ≤ 4 ^ 2 * N) ∪ I.biUnion S
      have hcU : (U.card : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) := by
        have h1 : U.card ≤ X.card + ∑ i ∈ I, (S i).card :=
          (card_union_le _ _).trans (Nat.add_le_add (card_filter_le _ _) card_biUnion_le)
        have h2 : ((∑ i ∈ I, (S i).card : ℕ) : ℝ) ≤
            Fintype.card ι * (16 * (N : ℝ) ^ ((1 : ℝ) / 100)) := by
          push_cast
          calc
            _ ≤ ∑ _i ∈ I, 16 * (N : ℝ) ^ ((1 : ℝ) / 100) :=
              sum_le_sum fun i hi => hcard (hs i hi).1
            _ = I.card * (16 * (N : ℝ) ^ ((1 : ℝ) / 100)) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast card_le_univ I
        have h3 : (U.card : ℝ) ≤ X.card + ((∑ i ∈ I, (S i).card : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hbU : ∀ x ∈ U, 0 < x ∧ x ≤ 4 ^ 2 * N := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact (mem_filter.mp hx).2
        · obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
          have h1 := (hs i hi).1.1.1 ⟨x, hxi⟩
          have h2 := ((hs i hi).1.2 x hxi).2.1
          dsimp only at h1
          omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hw b
      obtain ⟨T, ht, hfresh⟩ := hcell N (w b) (h b) 1 U hl hu h₁ h₂ h₃ h₄ one_pos
        (by norm_num) (pow_of_le_rpow hcU) hbU
      have fresh : ∀ x ∈ T, x ∉ U := fun x hx => by simpa using hfresh x hx
      have old : ∀ i ∈ I, Function.update S b T i = S i := fun i hi =>
        Function.update_of_ne (fun e : i = b => hb (e ▸ hi)) T S
      have new : Function.update S b T b = T := Function.update_self ..
      refine ⟨Function.update S b T, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · rw [new]
          refine ⟨ht, fun x hx hxX => fresh x hx (mem_union_left _ (mem_filter.mpr ⟨hxX, ?_⟩))⟩
          have h1 := ht.1.1 ⟨x, hx⟩
          have h2 := (ht.2 x hx).2.1
          dsimp only at h1
          omega
        · rw [old i hi]
          exact hs i hi
      · intro i hi j hj x hx hy
        rcases mem_insert.mp hi with rfl | hii <;> rcases mem_insert.mp hj with rfl | hjj
        · rfl
        · rw [new] at hx
          rw [old j hjj] at hy
          exact absurd (mem_union_right _ (mem_biUnion.mpr ⟨j, hjj, hy⟩)) (fresh x hx)
        · rw [new] at hy
          rw [old i hii] at hx
          exact absurd (mem_union_right _ (mem_biUnion.mpr ⟨i, hii, hx⟩)) (fresh x hy)
        · rw [old i hii] at hx
          rw [old j hjj] at hy
          exact hsep i hii j hjj x hx hy
  obtain ⟨S, hs, hsep⟩ := build univ
  refine ⟨S, fun i => (hs i (mem_univ i)).1.1, ?_, fun i => hcard (hs i (mem_univ i)).1,
    fun i j x => hsep i (mem_univ i) j (mem_univ j) x⟩
  intro i x hx
  have h1 := (hs i (mem_univ i)).1.2 x hx
  exact ⟨(hs i (mem_univ i)).2 x hx, h1.1, by have := h1.2.1; omega⟩

/-- **Avoiding lemma.** For all large `N`, integer rectangles with sides in
`[N/4, 4N]` are tiled simultaneously by squares of pairwise different sides,
none in the finite set `X`, all between `N^(995/1000)` and `N/8`, as long as
`|X| + 16 r N^(1/100) ≤ N^(97/100)` for `r` rectangles. Each rectangle uses at
most `16 N^(1/100)` squares. -/
public theorem avoiding : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [Fintype ι] (w h : ι → ℕ)
    (X : Finset ℕ), (∀ i, N ≤ 4 * w i ∧ w i ≤ 4 * N ∧ N ≤ 4 * h i ∧ h i ≤ 4 * N) →
    (X.card : ℝ) + 16 * Fintype.card ι * (N : ℝ) ^ ((1 : ℝ) / 100)
      ≤ (N : ℝ) ^ ((97 : ℝ) / 100) →
    ∃ S : ι → Finset ℕ, (∀ i, TilesRect (w i) (h i) (S i)) ∧
      (∀ i, ∀ x ∈ S i, x ∉ X ∧ N ^ 995 ≤ x ^ 1000 ∧ 8 * x ≤ N) ∧
      (∀ i, ((S i).card : ℝ) ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 100)) ∧
      (∀ i j x, x ∈ S i → x ∈ S j → i = j) := by
  obtain ⟨N₀, H⟩ := avoiding_squares
  refine ⟨N₀, fun N hN ι _ w h X hw hX => ?_⟩
  obtain ⟨S, h1, h2⟩ := H N hN w h X hw hX
  exact ⟨S, fun i => tilesRect_of_squares (h1 i), h2⟩

/-! ### One cell with a square in the middle -/

/-- The four rectangles around the square `[u, u+c] x [v, v+c]` in a cell of
sides `u+c+u'` and `v+c+v'`. For `c = 0` these are the four quadrants. -/
def gaps (c u u' v v' : ℕ) : Fin 4 → Box :=
  ![⟨0, 0, u + c, v⟩, ⟨u + c, 0, u', v + c⟩, ⟨u, v + c, c + u', v'⟩, ⟨0, v, u, c + v'⟩]

/-- The square and the four rectangles fill the cell. -/
theorem gaps_corners (c u u' v v' : ℕ) :
    CornerEq (u + c + u') (v + c + v')
      (Sum.elim (fun _ : Unit => ⟨u, v, c, c⟩) (gaps c u u' v v')) := by
  intro t
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
    Fin.sum_univ_succ, gaps, corner]
  simp
  ring_nf

/-- Pass from an indexed family of different sides to the set of its sides. -/
theorem squares_of_index {κ : Type} [Fintype κ] {w h : ℕ} {s : κ → ℕ} {S : Finset ℕ}
    (R : Squares w h s) (hs : Function.Injective s) (hS : ∀ x, x ∈ S ↔ ∃ k, s k = x) :
    Squares w h (fun x : ↥S => x.val) := by
  classical
  have he : univ.image s = S := by ext x; simp [hS]
  subst he
  exact R.inventory hs

/-- Tilings of the four rectangles give a tiling of the cell. -/
theorem fill_cell {c u u' v v' : ℕ} {T : Fin 4 → Finset ℕ} {S : Finset ℕ}
    (hT : ∀ j, Squares (gaps c u u' v v' j).w (gaps c u u' v v' j).h (fun s : ↥(T j) => s.val))
    (hd : ∀ i j x, x ∈ T i → x ∈ T j → i = j) (hc : ∀ j, c ∉ T j)
    (hS : ∀ x, x ∈ S ↔ (x = c ∧ c ≠ 0) ∨ ∃ j, x ∈ T j) :
    Squares (u + c + u') (v + c + v') (fun x : ↥S => x.val) := by
  have hg := gaps_corners c u u' v v'
  have inj : Function.Injective (fun q : Σ j, ↥(T j) => q.2.val) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ (e : x.val = y.val)
    obtain rfl := hd i j x.val x.property (e ▸ y.property)
    rw [Subtype.ext e]
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · have hg' : CornerEq (u + c + u') (v + c + v') (gaps c u u' v v') := by
      intro t
      rw [← hg t, Fintype.sum_sum_type]
      subst h0
      simp [corner]
    refine squares_of_index (hg'.fill (τ := fun j => ↥(T j)) (v := fun _ x => x.val) hT) inj ?_
    intro x
    rw [hS]
    constructor
    · rintro (⟨_, h⟩ | ⟨j, hj⟩)
      · exact absurd h0 h
      · exact ⟨⟨j, x, hj⟩, rfl⟩
    · rintro ⟨⟨j, y⟩, rfl⟩
      exact Or.inr ⟨j, y.property⟩
  · have hfill := CornerEq.patch (x := fun _ : Unit => (u : ℤ)) (y := fun _ => (v : ℤ))
      (s := fun _ => c) hg (fun _ => hpos) (τ := fun j => ↥(T j)) (v := fun _ x => x.val) hT
    refine squares_of_index hfill ?_ ?_
    · rintro (i | q) (j | q') e
      · rfl
      · exact absurd (show c ∈ T q'.1 from (show c = q'.2.val from e) ▸ q'.2.property) (hc _)
      · exact absurd (show c ∈ T q.1 from (show q.2.val = c from e) ▸ q.2.property) (hc _)
      · exact congrArg Sum.inr (inj e)
    · intro x
      rw [hS]
      constructor
      · rintro (⟨h, _⟩ | ⟨j, hj⟩)
        · exact ⟨Sum.inl (), h.symm⟩
        · exact ⟨Sum.inr ⟨j, x, hj⟩, rfl⟩
      · rintro ⟨i | ⟨j, y⟩, e⟩
        · exact Or.inl ⟨e.symm, hpos.ne'⟩
        · exact Or.inr ⟨j, (show y.val = x from e) ▸ y.property⟩

/-! ### Cells with prescribed squares -/

/-- The four rectangles left in a `w x h` cell by a centred square of side `c`. -/
def cellGaps (w h c : ℕ) : Fin 4 → Box :=
  gaps c ((w - c) / 2) (w - c - (w - c) / 2) ((h - c) / 2) (h - c - (h - c) / 2)

/-- The four rectangles are large enough for the filling lemma. -/
theorem cellGaps_sides {N w h c : ℕ} (hN : 4 ≤ N)
    (hw : N ≤ w ∧ w ≤ 2 * N ∧ N ≤ h ∧ h ≤ 2 * N) (hc : 4 * c ≤ N) (j : Fin 4) :
    N ≤ 4 * (cellGaps w h c j).w ∧ (cellGaps w h c j).w ≤ 4 * N ∧
      N ≤ 4 * (cellGaps w h c j).h ∧ (cellGaps w h c j).h ≤ 4 * N := by
  fin_cases j <;> simp [cellGaps, gaps] <;> omega

/-- `fill_cell` for a centred square, in terms of unit cells. -/
theorem fill_cellGaps {w h c : ℕ} {T : Fin 4 → Finset ℕ} {S : Finset ℕ}
    (hcw : c ≤ w) (hch : c ≤ h)
    (hT : ∀ j, Squares (cellGaps w h c j).w (cellGaps w h c j).h (fun s : ↥(T j) => s.val))
    (hd : ∀ i j x, x ∈ T i → x ∈ T j → i = j) (hc : ∀ j, c ∉ T j)
    (hS : ∀ x, x ∈ S ↔ (x = c ∧ c ≠ 0) ∨ ∃ j, x ∈ T j) : TilesRect w h S := by
  have h1 := tilesRect_of_squares (fill_cell hT hd hc hS)
  rwa [show (w - c) / 2 + c + (w - c - (w - c) / 2) = w by omega,
    show (h - c) / 2 + c + (h - c - (h - c) / 2) = h by omega] at h1

/-- **One stage.** Cells with sides in `[N, 2N]` are tiled simultaneously. Cell
`i` contains a square of side `c i` if `c i ≠ 0`. All other squares are new:
their sides avoid `X` and every `c j`, and all sides are different. -/
public theorem stage : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [Fintype ι] (w h c : ι → ℕ)
    (X : Finset ℕ), (∀ i, N ≤ w i ∧ w i ≤ 2 * N ∧ N ≤ h i ∧ h i ≤ 2 * N) →
    (∀ i, 4 * c i ≤ N) → (∀ i j, c i = c j → c i ≠ 0 → i = j) →
    (X.card : ℝ) + Fintype.card ι * (1 + 64 * (N : ℝ) ^ ((1 : ℝ) / 100))
      ≤ (N : ℝ) ^ ((97 : ℝ) / 100) →
    ∃ S : ι → Finset ℕ, (∀ i, TilesRect (w i) (h i) (S i)) ∧
      (∀ i, c i ≠ 0 → c i ∈ S i) ∧
      (∀ i, ∀ x ∈ S i, x = c i ∨
        (x ∉ X ∧ (∀ j, x ≠ c j) ∧ N ^ 995 ≤ x ^ 1000 ∧ 8 * x ≤ N)) ∧
      (∀ i, ((S i).card : ℝ) ≤ 1 + 64 * (N : ℝ) ^ ((1 : ℝ) / 100)) ∧
      (∀ i j x, x ∈ S i → x ∈ S j → i = j) := by
  classical
  obtain ⟨N₀, H⟩ := avoiding_squares
  refine ⟨max N₀ 4, ?_⟩
  intro N hN ι _ w h c X hw hc hinj hX
  obtain ⟨hN0, hN4⟩ := max_le_iff.mp hN
  have hsides (q : ι × Fin 4) := cellGaps_sides hN4 (hw q.1) (hc q.1) q.2
  have hcount : ((X ∪ univ.image c).card : ℝ) + 16 * Fintype.card (ι × Fin 4) *
      (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) := by
    have h1 : (X ∪ univ.image c).card ≤ X.card + Fintype.card ι :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have h2 : ((X ∪ univ.image c).card : ℝ) ≤ X.card + Fintype.card ι := by exact_mod_cast h1
    have h3 : (Fintype.card (ι × Fin 4) : ℝ) = Fintype.card ι * 4 := by simp
    rw [h3]
    linarith
  obtain ⟨T, hT, hTx, hTc, hTd⟩ := H N hN0 (fun q => (cellGaps (w q.1) (h q.1) (c q.1) q.2).w)
    (fun q => (cellGaps (w q.1) (h q.1) (c q.1) q.2).h)
    (X ∪ univ.image c) hsides hcount
  let S (i : ι) : Finset ℕ :=
    (if c i = 0 then ∅ else {c i}) ∪ univ.biUnion (fun j => T (i, j))
  have memS (i : ι) (x : ℕ) : x ∈ S i ↔ (x = c i ∧ c i ≠ 0) ∨ ∃ j, x ∈ T (i, j) := by
    simp only [S, mem_union, mem_biUnion, mem_univ, true_and]
    by_cases h0 : c i = 0 <;> simp [h0]
  have new (q : ι × Fin 4) (x : ℕ) (hx : x ∈ T q) : x ∉ X ∧ ∀ j, x ≠ c j := by
    have := (hTx q x hx).1
    simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at this
    exact ⟨this.1, fun j e => this.2 j e.symm⟩
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h2 := hw i
    have h3 := hc i
    have hT' (j : Fin 4) : Squares (cellGaps (w i) (h i) (c i) j).w
        (cellGaps (w i) (h i) (c i) j).h (fun s : ↥(T (i, j)) => s.val) := hT (i, j)
    exact fill_cellGaps (c := c i) (T := fun j => T (i, j)) (by omega) (by omega) hT'
      (fun j k x hj hk => congrArg Prod.snd (hTd _ _ x hj hk))
      (fun j hj => (new _ _ hj).2 i rfl) (memS i)
  · intro i hi
    exact (memS i _).2 (Or.inl ⟨rfl, hi⟩)
  · intro i x hx
    rcases (memS i x).1 hx with ⟨h, _⟩ | ⟨j, hj⟩
    · exact Or.inl h
    · exact Or.inr ⟨(new _ _ hj).1, (new _ _ hj).2, (hTx _ _ hj).2⟩
  · intro i
    have h1 : (S i).card ≤ 1 + ∑ j, (T (i, j)).card := by
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_biUnion_le)
      split <;> simp
    have h2 : ((S i).card : ℝ) ≤ 1 + ∑ j, ((T (i, j)).card : ℝ) := by exact_mod_cast h1
    have h3 : ∑ j, ((T (i, j)).card : ℝ) ≤ ∑ _j : Fin 4, 16 * (N : ℝ) ^ ((1 : ℝ) / 100) :=
      sum_le_sum fun j _ => hTc (i, j)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  · intro i j x hi hj
    rcases (memS i x).1 hi with ⟨h, h0⟩ | ⟨k, hk⟩ <;> rcases (memS j x).1 hj with ⟨h', _⟩ | ⟨l, hl⟩
    · exact hinj i j (h ▸ h') h0
    · exact absurd h ((new _ _ hl).2 i)
    · exact absurd h' ((new _ _ hk).2 j)
    · exact congrArg Prod.fst (hTd _ _ x hk hl)

end SquareTilings
