module

public import SquareTilings.Quarter
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Quarter-planes tiled with one square of each positive rational side (Theorem 2)

Boards have side `2^j`. At each stage everything is measured in units of `1/D`
for a suitable `D`, so that all squares have integer sides and `many_squares`
applies. A large multiple `D` makes room for the finitely many forbidden sides.
-/

@[expose] public section

namespace SquareTilings
open Finset

/-- Magnify a finite tiling by `d`. -/
def State.scale {r : ℕ} (d : ℕ) (s : State r) : State r where
  U := s.U.image (d * ·)
  k n := s.k (n / d)
  x n := d * s.x (n / d)
  y n := d * s.y (n / d)

/-- Magnifying an interval by `d`, seen on unit cells. -/
theorem scale_cell {d a n u : ℕ} (hd : 0 < d) :
    (d * a ≤ u ∧ u < d * a + d * n) ↔ (a ≤ u / d ∧ u / d < a + n) := by
  rw [Nat.le_div_iff_mul_le hd, Nat.div_lt_iff_lt_mul hd, Nat.add_mul, Nat.mul_comm a,
    Nat.mul_comm n]

/-- A magnified tiling is a tiling of the magnified boards. -/
theorem Good.scale {r d V : ℕ} {s : State r} (hd : 0 < d) (h : Good V s) :
    Good (d * V) (s.scale d) := by
  have hdiv (n : ℕ) : d * n / d = n := Nat.mul_div_cancel_left n hd
  have hcov (n u v : ℕ) : Covers ((s.scale d).x (d * n)) ((s.scale d).y (d * n)) (d * n) u v ↔
      Covers (s.x n) (s.y n) n (u / d) (v / d) := by
    simp only [State.scale, hdiv]
    unfold Covers
    have h1 := scale_cell (a := s.x n) (n := n) (u := u) hd
    have h2 := scale_cell (a := s.y n) (n := n) (u := v) hd
    tauto
  constructor
  · intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    have := h.1 n hn
    simp only [State.scale, hdiv, ← Nat.mul_add]
    exact ⟨Nat.mul_pos hd this.1, Nat.mul_le_mul_left _ this.2.1, Nat.mul_le_mul_left _ this.2.2⟩
  · intro c u v hu hv
    obtain ⟨n, ⟨hn, hk, hc⟩, hun⟩ := h.2 c (u / d) (v / d)
      (Nat.div_lt_of_lt_mul hu) (Nat.div_lt_of_lt_mul hv)
    refine ⟨d * n, ⟨mem_image_of_mem _ hn, by simpa [State.scale, hdiv] using hk,
      (hcov n u v).2 hc⟩, ?_⟩
    rintro m ⟨hm, hk', hc'⟩
    obtain ⟨n', hn', rfl⟩ := mem_image.mp hm
    rw [hun n' ⟨hn', by simpa [State.scale, hdiv] using hk', (hcov n' u v).1 hc'⟩]

/-- A finite set of squares with rational sides and positions. -/
structure QState (r : ℕ) where
  U : Finset ℚ
  pos : ℚ → Fin r × ℚ × ℚ

/-- Read an integer tiling in units of `1/D`. -/
def toQ {r : ℕ} (D : ℕ) (s : State r) : QState r where
  U := s.U.image fun n : ℕ => (n : ℚ) / D
  pos q := (s.k ⌊q * D⌋₊, (s.x ⌊q * D⌋₊ : ℚ) / D, (s.y ⌊q * D⌋₊ : ℚ) / D)

/-- Position of the square of side `n / D`. -/
theorem toQ_pos {r D : ℕ} (hD : 0 < D) (s : State r) (n : ℕ) :
    (toQ D s).pos ((n : ℚ) / D) = (s.k n, (s.x n : ℚ) / D, (s.y n : ℚ) / D) := by
  have h : (n : ℚ) / D * D = n := div_mul_cancel₀ _ (by exact_mod_cast hD.ne')
  simp only [toQ, h, Nat.floor_natCast]

/-- The real point `(u, v)` lies in the half-open square of side `q` at `(x, y)`. -/
def QCovers (x y q : ℚ) (u v : ℝ) : Prop :=
  ((x : ℝ) ≤ u ∧ u < x + q) ∧ ((y : ℝ) ≤ v ∧ v < y + q)

/-- A point lies in an interval with ends in `ℤ / D` iff its cell does. -/
theorem interval_floor {D a n : ℕ} (hD : 0 < D) {u : ℝ} (hu : 0 ≤ u) :
    ((((a : ℚ) / D : ℚ) : ℝ) ≤ u ∧ u < (((a : ℚ) / D : ℚ) : ℝ) + (((n : ℚ) / D : ℚ) : ℝ)) ↔
      (a ≤ ⌊u * D⌋₊ ∧ ⌊u * D⌋₊ < a + n) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h0 : 0 ≤ u * D := by positivity
  rw [Nat.le_floor_iff h0, Nat.floor_lt h0]
  push_cast
  rw [← add_div, div_le_iff₀ hD', lt_div_iff₀ hD']

/-- An integer tiling, read in units of `1/D`, covers every real point once. -/
theorem toQ_cover {r D V : ℕ} (hD : 0 < D) {s : State r} (h : Good (D * V) s) (c : Fin r)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u < V) (hv' : v < V) :
    ∃! q, q ∈ (toQ D s).U ∧ ((toQ D s).pos q).1 = c ∧
      QCovers ((toQ D s).pos q).2.1 ((toQ D s).pos q).2.2 q u v := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have fl {w : ℝ} (h0 : 0 ≤ w) (h1 : w < V) : ⌊w * D⌋₊ < D * V := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    rw [mul_comm (D : ℝ)]
    exact mul_lt_mul_of_pos_right h1 hD'
  have hcov (n : ℕ) : QCovers ((toQ D s).pos ((n : ℚ) / D)).2.1 ((toQ D s).pos ((n : ℚ) / D)).2.2
      ((n : ℚ) / D) u v ↔ Covers (s.x n) (s.y n) n ⌊u * D⌋₊ ⌊v * D⌋₊ := by
    rw [toQ_pos hD]
    unfold QCovers Covers
    rw [interval_floor hD hu, interval_floor hD hv]
    tauto
  obtain ⟨n, ⟨hn, hk, hc⟩, hun⟩ := h.2 c _ _ (fl hu hu') (fl hv hv')
  refine ⟨(n : ℚ) / D, ⟨mem_image_of_mem _ hn, by rw [toQ_pos hD]; exact hk, (hcov n).2 hc⟩, ?_⟩
  rintro q ⟨hq, hk', hc'⟩
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hq
  rw [hun m ⟨hm, by rw [toQ_pos hD] at hk'; exact hk', (hcov m).1 hc'⟩]

/-- `T'` contains the squares of `T` at the same places. -/
def QExtends {r : ℕ} (T T' : QState r) : Prop := T.U ⊆ T'.U ∧ ∀ q ∈ T.U, T'.pos q = T.pos q

/-- **Theorem 2.** One square of each positive rational side can be shared out so
that `r` quarter-planes are tiled. -/
theorem rational_quarter_planes (r : ℕ) (hr : 1 ≤ r) :
    ∃ (k : ℚ → Fin r) (x y : ℚ → ℚ), (∀ q, 0 < q → 0 ≤ x q ∧ 0 ≤ y q) ∧
      ∀ (c : Fin r) (u v : ℝ), 0 ≤ u → 0 ≤ v →
        ∃! q : ℚ, 0 < q ∧ k q = c ∧ QCovers (x q) (y q) q u v := by
  classical
  obtain ⟨N₀, H⟩ := many_squares
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let V (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ j
  have hV0 (j : ℕ) : V j = 0 ∨ V j = 2 ^ j := by simp only [V]; split <;> simp
  have hV1 (j : ℕ) : V (j + 1) = 2 * 2 ^ j := by
    simp only [V, Nat.succ_ne_zero, ite_false, pow_succ']
  let I (j : ℕ) (T : QState r) : Prop :=
    (∃ (D : ℕ) (s : State r), 0 < D ∧ Good (D * V j) s ∧ T = toQ D s) ∧
    ∀ i, i < j → 0 < e i.unpair.1 → 4 * e i.unpair.1 ≤ 2 ^ i → e i.unpair.1 ∈ T.U
  have step : ∀ j T, I j T → ∃ T', I (j + 1) T' ∧ QExtends T T' := by
    rintro j T ⟨⟨D₀, s₀, hD₀, hs₀, rfl⟩, hall⟩
    let q₀ := e j.unpair.1
    let c := s₀.U.card + 65 * Fintype.card (Blocks r 2 (V j))
    let m := c ^ 2 + N₀ + 1
    let d := q₀.den * m
    have hd : 0 < d := Nat.mul_pos q₀.den_pos (Nat.succ_pos _)
    let D := D₀ * d
    have hD : 0 < D := Nat.mul_pos hD₀ hd
    let W := D * 2 ^ j
    have hmW : m ≤ W := by
      calc
        m ≤ d := Nat.le_mul_of_pos_left _ q₀.den_pos
        _ ≤ D := Nat.le_mul_of_pos_left _ hD₀
        _ ≤ W := Nat.le_mul_of_pos_right _ (by positivity)
    have hcm : c ^ 2 + N₀ + 1 = m := rfl
    have hWpos : 1 ≤ W := by omega
    have hs : Good (D * V j) (s₀.scale d) := by
      have := hs₀.scale hd
      rwa [← mul_assoc, mul_comm d D₀] at this
    have : Nonempty (Blocks r 2 (V j)) :=
      ⟨⟨⟨0, hr⟩, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Or.inr (by simp)⟩⟩⟩
    have hc1 : 1 ≤ c := by
      have : 0 < Fintype.card (Blocks r 2 (V j)) := Fintype.card_pos
      show 1 ≤ s₀.U.card + 65 * Fintype.card (Blocks r 2 (V j))
      omega
    -- the numerator of `q₀` over `D`
    let a : ℕ := ⌊q₀ * D⌋₊
    have ha (h0 : 0 < q₀) : (a : ℚ) = q₀ * D := by
      have h1 : q₀ * D = ((q₀.num.toNat * (D₀ * m) : ℕ) : ℚ) := by
        have h2 : ((q₀.num.toNat : ℕ) : ℚ) = (q₀.num : ℚ) := by
          have : ((q₀.num.toNat : ℕ) : ℤ) = q₀.num := Int.toNat_of_nonneg (Rat.num_pos.mpr h0).le
          exact_mod_cast this
        have h3 : q₀ * (q₀.den : ℚ) = q₀.num := Rat.mul_den_eq_num q₀
        simp only [D, d]
        push_cast
        rw [h2, ← h3]
        ring
      simp only [a]
      rw [h1, Nat.floor_natCast]
    let F : Finset ℕ := if 0 < q₀ ∧ 4 * q₀ ≤ 2 ^ j ∧ q₀ ∉ (toQ D₀ s₀).U then {a} else ∅
    have hF : ∀ x ∈ F, x = a ∧ 0 < q₀ ∧ 4 * q₀ ≤ 2 ^ j ∧ q₀ ∉ (toQ D₀ s₀).U := by
      intro x hx
      simp only [F] at hx
      split at hx
      · next h => exact ⟨mem_singleton.mp hx, h⟩
      · exact absurd hx (notMem_empty x)
    have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
    obtain ⟨S, h1, h2, h3, -, -, h6⟩ := H 1 W W (by simp) le_rfl (by omega) hWpos
      (κ := Blocks r 2 (V j)) F (s₀.scale d).U
      (by simp only [F]; split <;> simp)
      (fun x hx => by
        obtain ⟨rfl, h0, h4, -⟩ := hF x hx
        have e1 := ha h0
        constructor
        · have : (0 : ℚ) < a := by rw [e1]; positivity
          exact_mod_cast this
        · have : 4 * (a : ℚ) ≤ (W : ℕ) := by
            rw [e1]
            simp only [W]
            push_cast
            nlinarith
          exact_mod_cast this) (by
      have hbud : c ^ 25 ≤ W ^ 24 := by
        calc
          c ^ 25 ≤ c ^ (2 * 24) := Nat.pow_le_pow_right hc1 (by norm_num)
          _ = (c ^ 2) ^ 24 := pow_mul _ _ _
          _ ≤ W ^ 24 := Nat.pow_le_pow_left (by omega) _
      refine le_trans ?_ (budget hWpos hbud)
      have e1 := one_le_root hWpos
      have e2 : ((s₀.scale d).U.card : ℝ) ≤ s₀.U.card := by exact_mod_cast card_image_le
      have e3 : (0 : ℝ) ≤ s₀.U.card := Nat.cast_nonneg _
      simp only [c]
      push_cast
      nlinarith)
    have hnew : ∀ b, ∀ x ∈ S b, x ∉ (s₀.scale d).U := by
      intro b x hx
      rcases h3 b x hx with h | h
      · obtain ⟨rfl, h0, -, hU⟩ := hF x h
        intro hmem
        obtain ⟨n, hn, hna⟩ := mem_image.mp hmem
        apply hU
        refine mem_image.mpr ⟨n, hn, ?_⟩
        have e1 := ha h0
        rw [← hna] at e1
        have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
        have hD₀' : (D₀ : ℚ) ≠ 0 := by exact_mod_cast hD₀.ne'
        simp only [D] at e1
        push_cast at e1
        rw [div_eq_iff hD₀']
        apply mul_left_cancel₀ hd'
        rw [e1]
        ring
      · exact h.1
    have hVW : D * V j = 0 ∨ D * V j = W := by
      rcases hV0 j with h | h
      · left; rw [h, Nat.mul_zero]
      · right; rw [h]
    -- `Blocks` only depends on whether the old board is empty
    have hBl : ∀ p : Fin 2 × Fin 2, (V j = 0 ∨ ¬ (p.1.val = 0 ∧ p.2.val = 0)) ↔
        (D * V j = 0 ∨ ¬ (p.1.val = 0 ∧ p.2.val = 0)) := by
      intro p
      have : D * V j = 0 ↔ V j = 0 := by
        rw [Nat.mul_eq_zero]
        exact ⟨fun h => h.resolve_left hD.ne', Or.inr⟩
      rw [this]
    let E : Blocks r 2 (D * V j) ≃ Blocks r 2 (V j) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun p => (hBl p).symm)
    obtain ⟨s', g1, g2, g3⟩ := place (P := 2) hr (by norm_num) hWpos hVW (s₀.scale d) hs
      (fun b => S (E b)) (fun b => h1 _) (fun b b' x hx hx' => E.injective (h6 _ _ x hx hx'))
      (fun b => hnew _)
    have hext : QExtends (toQ D₀ s₀) (toQ D s') := by
      have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      have hq (z : ℕ) : ((d * z : ℕ) : ℚ) / D = (z : ℚ) / D₀ := by
        simp only [D]
        push_cast
        rw [mul_comm (D₀ : ℚ), mul_div_mul_left _ _ hd']
      constructor
      · intro q hq'
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hq'
        exact mem_image.mpr ⟨d * n, g2.1 (mem_image_of_mem _ hn), hq n⟩
      · intro q hq'
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hq'
        rw [toQ_pos hD₀, ← hq n, toQ_pos hD]
        obtain ⟨f1, f2, f3⟩ := g2.2 (d * n) (mem_image_of_mem _ hn)
        rw [f1, f2, f3]
        simp only [State.scale, Nat.mul_div_cancel_left n hd, hq]
    refine ⟨toQ D s', ⟨⟨D, s', hD, ?_, rfl⟩, ?_⟩, hext⟩
    · rw [hV1]
      have : D * (2 * 2 ^ j) = 2 * W := by simp only [W]; ring
      rw [this]
      exact g1
    · intro i hi h0 h4
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hext.1 (hall i h h0 h4)
      · by_cases hU : q₀ ∈ (toQ D₀ s₀).U
        · exact hext.1 hU
        · have haF : a ∈ F := by
            simp only [F]
            rw [ite_eq_left ⟨h0, h4, hU⟩]
            exact mem_singleton_self a
          obtain ⟨b, hb⟩ := h2 a haF
          refine mem_image.mpr ⟨a, ?_, ?_⟩
          · rw [g3]
            exact mem_union_right _ (mem_biUnion.mpr ⟨E.symm b, mem_univ _, by simpa using hb⟩)
          · rw [ha h0]
            exact mul_div_cancel_right₀ _ hDQ.ne'
  let T₀ : QState r := toQ 1 ⟨∅, fun _ => ⟨0, hr⟩, fun _ => 0, fun _ => 0⟩
  have h₀ : I 0 T₀ :=
    ⟨⟨1, _, one_pos, ⟨by simp, fun c u v hu => absurd hu (by simp [V])⟩, rfl⟩,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨f, hf⟩ := exists_seq I QExtends T₀ h₀ step
  have mono : ∀ i j, i ≤ j → QExtends (f i) (f j) := by
    intro i j hij
    induction hij with
    | refl => exact ⟨Subset.refl _, fun _ _ => rfl⟩
    | @step m _ ih =>
      have h : QExtends (f m) (f (m + 1)) := (hf m).2
      exact ⟨ih.1.trans h.1, fun q hq => (h.2 q (ih.1 hq)).trans (ih.2 q hq)⟩
  have reach : ∀ q : ℚ, 0 < q → ∃ j, q ∈ (f j).U := by
    intro q hq
    obtain ⟨i, rfl⟩ := he q
    obtain ⟨m, hm⟩ := exists_nat_ge (4 * e i)
    have h1 : m ≤ Nat.pair i m := Nat.right_le_pair i m
    refine ⟨Nat.pair i m + 1, ?_⟩
    have h2 := (hf (Nat.pair i m + 1)).1.2 (Nat.pair i m) (Nat.lt_succ_self _)
    simp only [Nat.unpair_pair] at h2
    refine h2 hq (hm.trans ?_)
    have h3 : m ≤ 2 ^ Nat.pair i m := h1.trans Nat.lt_two_pow_self.le
    exact_mod_cast h3
  have member : ∀ j, ∀ q ∈ (f j).U, 0 < q ∧ 0 ≤ ((f j).pos q).2.1 ∧ 0 ≤ ((f j).pos q).2.2 := by
    intro j q hq
    obtain ⟨⟨D, s, hD, hs, hT⟩, -⟩ := (hf j).1
    rw [hT] at hq ⊢
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
    have h1 : 0 < n := (hs.1 n hn).1
    rw [toQ_pos hD]
    exact ⟨by positivity, by positivity, by positivity⟩
  let J (q : ℚ) : ℕ := if h : ∃ j, q ∈ (f j).U then h.choose else 0
  have hJ (q : ℚ) (h : ∃ j, q ∈ (f j).U) : q ∈ (f (J q)).U := by
    simp only [J, h, dite_true]; exact h.choose_spec
  have same : ∀ j, ∀ q ∈ (f j).U, (f (J q)).pos q = (f j).pos q := by
    intro j q hq
    have h1 := hJ q ⟨j, hq⟩
    exact ((mono _ _ (le_max_right j (J q))).2 q h1).symm.trans
      ((mono _ _ (le_max_left j (J q))).2 q hq)
  refine ⟨fun q => ((f (J q)).pos q).1, fun q => ((f (J q)).pos q).2.1,
    fun q => ((f (J q)).pos q).2.2, fun q hq => (member _ q (hJ q (reach q hq))).2, ?_⟩
  intro c u v hu hv
  obtain ⟨m, hm⟩ := exists_nat_gt (max u v)
  have cover (j : ℕ) (hj : m + 1 ≤ j) : ∃! q, q ∈ (f j).U ∧ ((f j).pos q).1 = c ∧
      QCovers ((f j).pos q).2.1 ((f j).pos q).2.2 q u v := by
    obtain ⟨⟨D, s, hD, hs, hT⟩, -⟩ := (hf j).1
    have h1 : m ≤ V j := by
      have h2 : j ≠ 0 := by omega
      have h3 : j < 2 ^ j := Nat.lt_two_pow_self
      simp only [V, h2, ite_false]
      omega
    have h2 : (m : ℝ) ≤ V j := by exact_mod_cast h1
    have := toQ_cover hD hs c hu hv ((le_max_left u v).trans_lt (hm.trans_le h2))
      ((le_max_right u v).trans_lt (hm.trans_le h2))
    rw [← hT] at this
    exact this
  obtain ⟨q, ⟨hq, hk, hc⟩, -⟩ := cover (m + 1) le_rfl
  refine ⟨q, ⟨(member _ q hq).1, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [same _ q hq]; exact hk
  · dsimp only
    rw [same _ q hq]; exact hc
  · rintro q' ⟨hq', hk', hc'⟩
    dsimp only at hk' hc'
    obtain ⟨i, hi⟩ := reach q' hq'
    have h1 := (mono i _ (le_max_left i (m + 1))).1 hi
    have h2 := (mono _ _ (le_max_right i (m + 1))).1 hq
    have h3 := (mono _ _ (le_max_right i (m + 1))).2 q hq
    rw [same _ q' h1] at hk' hc'
    exact (cover (max i (m + 1)) (le_max_right _ _)).unique ⟨h1, hk', hc'⟩
      ⟨h2, by rw [h3]; exact hk, by rw [h3]; exact hc⟩

/-- One square of each positive rational side tiles the half-plane `v ≥ 0`: the closed
squares cover it, and any two are separated by a horizontal or vertical line. -/
theorem rational_half_plane : ∃ x y : ℚ → ℚ, (∀ q, 0 < q → 0 ≤ y q) ∧
    (∀ u v : ℝ, 0 ≤ v → ∃ q : ℚ, 0 < q ∧ ((x q : ℝ) ≤ u ∧ u ≤ x q + q) ∧
      ((y q : ℝ) ≤ v ∧ v ≤ y q + q)) ∧
    ∀ p q, 0 < p → 0 < q → p ≠ q →
      x p + p ≤ x q ∨ x q + q ≤ x p ∨ y p + p ≤ y q ∨ y q + q ≤ y p := by
  obtain ⟨k, x, y, h0, h⟩ := rational_quarter_planes 2 (by norm_num)
  have two (q : ℚ) (hk : k q ≠ 0) : k q = 1 := by omega
  refine ⟨fun q => if k q = 0 then x q else -x q - q, y, fun q hq => (h0 q hq).2, ?_, ?_⟩
  · intro u v hv
    rcases le_total 0 u with hu | hu
    · obtain ⟨q, ⟨hq, hk, ⟨h1, h2⟩, h3, h4⟩, -⟩ := h 0 u v hu hv
      exact ⟨q, hq, by simpa [hk] using ⟨h1, h2.le⟩, h3, h4.le⟩
    · obtain ⟨q, ⟨hq, hk, ⟨h1, h2⟩, h3, h4⟩, -⟩ := h 1 (-u) v (by linarith) hv
      refine ⟨q, hq, ?_, h3, h4.le⟩
      simp only [hk, one_ne_zero, ite_false]
      push_cast
      constructor <;> linarith
  · intro p q hp hq hne
    by_contra! hsep
    obtain ⟨h1, h2, h3, h4⟩ := hsep
    have hxp := (h0 p hp).1
    have hxq := (h0 q hq).1
    have hk : k p = k q := by
      by_cases kp : k p = 0 <;> by_cases kq : k q = 0
      · rw [kp, kq]
      · simp only [kp, kq, ite_true, ite_false] at h1 h2
        linarith
      · simp only [kp, kq, ite_true, ite_false] at h1 h2
        linarith
      · rw [two p kp, two q kq]
    have h5 : x q < x p + p ∧ x p < x q + q := by
      by_cases kq : k q = 0
      · simp only [hk, kq, ite_true] at h1 h2
        exact ⟨h1, h2⟩
      · simp only [hk, kq, ite_false] at h1 h2
        constructor <;> linarith
    refine hne ((h (k q) ((max (x p) (x q) : ℚ) : ℝ) ((max (y p) (y q) : ℚ) : ℝ) ?_ ?_).unique
      ⟨hp, hk, ⟨?_, ?_⟩, ?_, ?_⟩ ⟨hq, rfl, ⟨?_, ?_⟩, ?_, ?_⟩)
    · exact_mod_cast hxp.trans (le_max_left _ _)
    · exact_mod_cast (h0 p hp).2.trans (le_max_left _ _)
    · exact_mod_cast le_max_left _ _
    · exact_mod_cast max_lt (by linarith) h5.1
    · exact_mod_cast le_max_left _ _
    · exact_mod_cast max_lt (by linarith) h3
    · exact_mod_cast le_max_right _ _
    · exact_mod_cast max_lt h5.2 (by linarith)
    · exact_mod_cast le_max_right _ _
    · exact_mod_cast max_lt h4 (by linarith)

end SquareTilings
