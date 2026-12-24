module

public import SquareTilings.Quarter
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Two slit planes glued crosswise

Cut two planes along a ray and glue each side of one cut to the opposite side of
the other. The resulting surface is the Riemann surface of the square root: its
points are the complex numbers `w`, and `w ↦ w ^ 2` sends a point of the surface to
the point of the plane below it. A square on the surface is a compact set that this
map sends injectively onto a square of the plane.

The surface consists of eight quarter-planes, the sectors of angle `π / 4` between
the rays through the powers of `ζ`, where `ζ ^ 2 = i`.
-/

@[expose] public section

namespace SquareTilings
open Complex Set

/-- The sector `0 ≤ im z ≤ re z`, which squaring maps onto the closed first quadrant. -/
def Sector (z : ℂ) : Prop := 0 ≤ z.im ∧ z.im ≤ z.re

theorem Sector.sq {z : ℂ} (h : Sector z) : 0 ≤ (z ^ 2).re ∧ 0 ≤ (z ^ 2).im := by
  obtain ⟨h0, h1⟩ := h
  constructor <;> simp only [pow_two, mul_re, mul_im] <;> nlinarith

/-- Squaring is injective on the sector. -/
theorem Sector.injective {z w : ℂ} (hz : Sector z) (hw : Sector w) (h : z ^ 2 = w ^ 2) :
    z = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact h
  · obtain ⟨h0, h1⟩ := hz
    obtain ⟨h2, h3⟩ := hw
    rw [h] at h0 h1
    simp only [neg_im, neg_re] at h0 h1
    rw [h]
    apply Complex.ext <;> simp only [neg_im, neg_re] <;> linarith

/-- Every point of the closed first quadrant has a square root in the sector. -/
theorem Sector.exists_root {p : ℂ} (h0 : 0 ≤ p.re) (h1 : 0 ≤ p.im) :
    ∃ z, Sector z ∧ z ^ 2 = p := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq p (n := 2) (by norm_num)
  have hre : p.re = z.re * z.re - z.im * z.im := by rw [← hz]; simp [pow_two]
  have him : p.im = 2 * (z.re * z.im) := by rw [← hz]; simp [pow_two]; ring
  have key (w : ℂ) (hw : w ^ 2 = p) (hr : 0 ≤ w.re) (h2 : 0 ≤ w.re * w.im)
      (h3 : w.im * w.im ≤ w.re * w.re) : Sector w := by
    have h4 : |w.im| ≤ |w.re| := abs_le_iff_mul_self_le.mpr h3
    rw [abs_of_nonneg hr] at h4
    refine ⟨?_, (le_abs_self _).trans h4⟩
    rcases hr.lt_or_eq with h5 | h5
    · exact nonneg_of_mul_nonneg_right h2 h5
    · rw [← h5] at h4
      exact (abs_nonpos_iff.mp h4).ge
  rcases le_total 0 z.re with hr | hr
  · exact ⟨z, key z hz hr (by linarith) (by linarith), hz⟩
  · refine ⟨-z, key (-z) (by rw [neg_sq, hz]) ?_ ?_ ?_, by rw [neg_sq, hz]⟩ <;>
      simp only [neg_re, neg_im] <;> nlinarith

/-- The closed square of side `n` with lower left corner `(a, b)`. -/
def Box (a b : ℝ) (n : ℕ) : Set ℂ :=
  {z | (a ≤ z.re ∧ z.re ≤ a + n) ∧ (b ≤ z.im ∧ z.im ≤ b + n)}

/-- The square of side `n` at `(x, y)` in the quarter-plane number `k` of the surface. -/
def leaf (ζ : ℂ) (k x y n : ℕ) : Set ℂ :=
  (fun z => ζ ^ k * z) '' {z | Sector z ∧ z ^ 2 ∈ Box x y n}

theorem isCompact_leaf (ζ : ℂ) (k x y n : ℕ) : IsCompact (leaf ζ k x y n) := by
  refine IsCompact.image ?_ (by fun_prop)
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : Continuous fun z : ℂ => (z ^ 2).re := by fun_prop
    have h2 : Continuous fun z : ℂ => (z ^ 2).im := by fun_prop
    exact ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le continuous_im continuous_re)).inter
      (((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)).inter
        ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := x + n + y + n + 1)).subset ?_
    rintro z ⟨hz, ⟨-, h1⟩, -, h2⟩
    have h3 := (norm_le_abs_re_add_abs_im (z ^ 2)).trans_eq
      (by rw [abs_of_nonneg hz.sq.1, abs_of_nonneg hz.sq.2])
    rw [norm_pow] at h3
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg z]

variable {ζ : ℂ} (hζ : ζ ^ 2 = I)
include hζ

theorem root_ne_zero : ζ ≠ 0 := by
  rintro rfl
  exact I_ne_zero (by simpa using hζ.symm)

theorem root_pow_ne_zero (k : ℕ) : ζ ^ k ≠ 0 := pow_ne_zero _ (root_ne_zero hζ)

theorem sq_turn (k : ℕ) (z : ℂ) : (ζ ^ k * z) ^ 2 = I ^ k * z ^ 2 := by
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hζ]

/-- The surface map is injective on each square. -/
theorem injOn_leaf (k x y n : ℕ) : InjOn (fun w : ℂ => w ^ 2) (leaf ζ k x y n) := by
  rintro _ ⟨z, ⟨hz, -⟩, rfl⟩ _ ⟨w, ⟨hw, -⟩, rfl⟩ h
  simp only [sq_turn hζ] at h
  rw [hz.injective hw (mul_left_cancel₀ (pow_ne_zero _ I_ne_zero) h)]

omit hζ in
/-- A quarter turn sends a square to a square. -/
theorem turn_box (k : ℕ) (a b : ℝ) (n : ℕ) :
    ∃ a' b' : ℝ, (fun z => I ^ k * z) '' Box a b n = Box a' b' n := by
  induction k with
  | zero => exact ⟨a, b, by simp⟩
  | succ k ih =>
    obtain ⟨a', b', h⟩ := ih
    refine ⟨-b' - n, a', ?_⟩
    have e : (fun z => I ^ (k + 1) * z) = (fun z => I * z) ∘ fun z => I ^ k * z := by
      funext z
      simp only [Function.comp, pow_succ]
      ring
    rw [e, image_comp, h]
    ext z
    constructor
    · rintro ⟨w, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      simp only [Box, mem_ofPred_eq, I_mul_re, I_mul_im]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨-I * z, ?_, by simp [← mul_assoc]⟩
      simp only [Box, mem_ofPred_eq, neg_mul, neg_re, neg_im, I_mul_re, I_mul_im]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Below each square of the surface lies a square of the plane. -/
theorem image_leaf (k x y n : ℕ) :
    ∃ a b : ℝ, (fun w : ℂ => w ^ 2) '' leaf ζ k x y n = Box a b n := by
  obtain ⟨a, b, h⟩ := turn_box k x y n
  refine ⟨a, b, ?_⟩
  rw [← h]
  ext p
  constructor
  · rintro ⟨_, ⟨z, ⟨-, hb⟩, rfl⟩, rfl⟩
    exact ⟨z ^ 2, hb, (sq_turn hζ k z).symm⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Sector.exists_root (p := q)
      ((Nat.cast_nonneg x).trans hq.1.1) ((Nat.cast_nonneg y).trans hq.2.1)
    exact ⟨_, ⟨z, ⟨hz, hq⟩, rfl⟩, sq_turn hζ k z⟩

omit hζ in
/-- Each point of the plane is a quarter turn of a point of the closed first quadrant. -/
theorem exists_quadrant (p : ℂ) : ∃ j < 4, ∃ q : ℂ, 0 ≤ q.re ∧ 0 ≤ q.im ∧ I ^ j * q = p := by
  have turn (j : ℕ) (q : ℂ) (h : I ^ j * q = p) (h0 : 0 ≤ q.re) (h1 : 0 ≤ q.im) (hj : j < 4) :
      ∃ j < 4, ∃ q : ℂ, 0 ≤ q.re ∧ 0 ≤ q.im ∧ I ^ j * q = p := ⟨j, hj, q, h0, h1, h⟩
  have i3 : I ^ 3 = -I := I_pow_three
  rcases le_total 0 p.re with h0 | h0 <;> rcases le_total 0 p.im with h1 | h1
  · exact turn 0 p (by simp) h0 h1 (by norm_num)
  · refine turn 3 (I * p) (by rw [i3, ← mul_assoc]; simp) ?_ ?_ (by norm_num) <;> simpa
  · refine turn 1 (-I * p) (by rw [← mul_assoc]; simp) ?_ ?_ (by norm_num) <;> simpa
  · refine turn 2 (-p) (by simp) ?_ ?_ (by norm_num) <;> simpa

/-- The eight sectors cover the surface. -/
theorem exists_sector (w : ℂ) : ∃ k < 8, ∃ z, Sector z ∧ ζ ^ k * z = w := by
  obtain ⟨j, hj, q, h0, h1, hq⟩ := exists_quadrant (w ^ 2)
  obtain ⟨z, hz, rfl⟩ := Sector.exists_root h0 h1
  rw [← sq_turn hζ] at hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with h | h
  · exact ⟨j, by omega, z, hz, h⟩
  · refine ⟨j + 4, by omega, z, hz, ?_⟩
    have h4 : ζ ^ 4 = -1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hζ, I_sq]
    rw [pow_add, h4, mul_neg_one, neg_mul, h, neg_neg]

omit hζ in
/-- Points strictly inside the first quadrant stay apart under different quarter turns. -/
theorem quadrant_unique {p q : ℂ} (hp : 0 < p.re ∧ 0 < p.im) (hq : 0 < q.re ∧ 0 < q.im) :
    ∀ {d : ℕ}, d < 4 → I ^ d * p = q → d = 0 := by
  intro d hd h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  interval_cases d
  · rfl
  · simp at hre
    linarith
  · simp at hre
    linarith
  · simp only [I_pow_three, neg_mul, neg_im, I_mul_im] at him
    linarith

/-- The sectors meet only above the axes. -/
theorem sector_unique {k l : ℕ} (hkl : k ≤ l) (hl : l < 8) {z w : ℂ} (hz : Sector z)
    (hw : Sector w) (hz' : 0 < (z ^ 2).re ∧ 0 < (z ^ 2).im)
    (hw' : 0 < (w ^ 2).re ∧ 0 < (w ^ 2).im) (h : ζ ^ k * z = ζ ^ l * w) : k = l ∧ z = w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  have h1 : z = ζ ^ d * w := by
    rw [pow_add, mul_assoc] at h
    exact mul_left_cancel₀ (root_pow_ne_zero hζ k) h
  have h2 : I ^ d * w ^ 2 = z ^ 2 := by rw [h1, sq_turn hζ]
  have h3 : d % 4 = 0 := by
    refine quadrant_unique hw' hz' (Nat.mod_lt _ (by norm_num)) ?_
    rw [← h2, ← I_pow_eq_pow_mod]
  have h4 : z = w := hz.injective hw (by
    rw [← h2, I_pow_eq_pow_mod, h3, pow_zero, one_mul])
  rcases (by omega : d = 0 ∨ d = 4) with rfl | rfl
  · exact ⟨rfl, h4⟩
  · have h5 : ζ ^ 4 = -1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hζ, I_sq]
    rw [h5, neg_one_mul, ← h4] at h1
    have : z = 0 := self_eq_neg.mp h1
    simp [this] at hz'

omit hζ in
/-- A nonempty open set contains a point whose square has no integer coordinate. -/
theorem exists_generic {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ w ∈ U, ∀ m : ℤ, (w ^ 2).re ≠ m ∧ (w ^ 2).im ≠ m := by
  have hopen : IsOpenMap fun w : ℂ => w ^ 2 := (isOpenQuotientMap_pow 2).isOpenMap
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen U hU) _ (mem_image_of_mem _ hw₀)
  have dense (c : ℝ) : ∃ t, |t - c| < ε / 2 ∧ ∀ m : ℤ, t ≠ m := by
    obtain ⟨t, ht, h1, h2⟩ := exists_irrational_btwn (show c < c + ε / 2 by linarith)
    exact ⟨t, by rw [abs_lt]; constructor <;> linarith, fun m => ht.ne_int m⟩
  obtain ⟨a, ha, ha'⟩ := dense (w₀ ^ 2).re
  obtain ⟨b, hb, hb'⟩ := dense (w₀ ^ 2).im
  have hmem : (⟨a, b⟩ : ℂ) ∈ Metric.ball (w₀ ^ 2) ε := by
    rw [Metric.mem_ball, dist_eq]
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [sub_re, sub_im]
    linarith
  obtain ⟨w, hw, e⟩ := hball hmem
  have e' : w ^ 2 = ⟨a, b⟩ := e
  exact ⟨w, hw, fun m => by rw [e']; exact ⟨ha' m, hb' m⟩⟩

omit hζ in
/-- One square of each side `1, 2, 3, …` tiles two slit planes glued crosswise. -/
theorem slit_planes : ∃ T : ℕ → Set ℂ,
    (∀ n, IsCompact (T n) ∧ InjOn (fun w : ℂ => w ^ 2) (T n) ∧
      ∃ a b : ℝ, (fun w : ℂ => w ^ 2) '' T n = Box a b n) ∧
    (∀ w, ∃ n, 1 ≤ n ∧ w ∈ T n) ∧
    ∀ m n, 1 ≤ m → 1 ≤ n → m ≠ n → Disjoint (interior (T m)) (interior (T n)) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq I (n := 2) (by norm_num)
  obtain ⟨k, x, y, h, -⟩ := quarter_planes 8 (by norm_num)
  refine ⟨fun n => leaf ζ (k n) (x n) (y n) n, fun n => ⟨isCompact_leaf .., injOn_leaf hζ ..,
    image_leaf hζ ..⟩, fun w => ?_, fun m n hm hn hmn => ?_⟩
  · obtain ⟨c, hc, z, hz, rfl⟩ := exists_sector hζ w
    obtain ⟨n, ⟨hn, hk, h1, h2, h3, h4⟩, -⟩ := h ⟨c, hc⟩ ⌊(z ^ 2).re⌋₊ ⌊(z ^ 2).im⌋₊
    refine ⟨n, hn, z, ⟨hz, ⟨?_, ?_⟩, ?_, ?_⟩, by simp [hk]⟩
    · exact (Nat.le_floor_iff hz.sq.1).mp h1
    · exact_mod_cast ((Nat.floor_lt hz.sq.1).mp h2).le
    · exact (Nat.le_floor_iff hz.sq.2).mp h3
    · exact_mod_cast ((Nat.floor_lt hz.sq.2).mp h4).le
  · rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨w, ⟨hwm, hwn⟩, hgen⟩ :=
      exists_generic (isOpen_interior.inter isOpen_interior) hne
    obtain ⟨z, ⟨hz, hzb⟩, ez⟩ := interior_subset hwm
    obtain ⟨z', ⟨hz', hzb'⟩, ez'⟩ := interior_subset hwn
    have generic (j : ℕ) (q : ℂ) (e : ζ ^ j * q = w) (t : ℤ) :
        (q ^ 2).re ≠ t ∧ (q ^ 2).im ≠ t := by
      have e1 : I ^ (j % 4) * q ^ 2 = w ^ 2 := by rw [← I_pow_eq_pow_mod, ← sq_turn hζ, e]
      have h1 := hgen t
      have h2 := hgen (-t)
      rw [← e1] at h1 h2
      have : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
      generalize q ^ 2 = p at h1 h2 ⊢
      generalize j % 4 = i at h1 h2 this
      push_cast at h2
      interval_cases i <;>
        simp only [pow_zero, one_mul, pow_one, I_sq, I_pow_three, neg_mul, neg_re, neg_im,
          I_mul_re, I_mul_im, neg_neg, ne_eq, neg_inj] at h1 h2 ⊢ <;> tauto
    have pos (j : ℕ) (q : ℂ) (hq : Sector q) (e : ζ ^ j * q = w) :
        0 < (q ^ 2).re ∧ 0 < (q ^ 2).im := by
      have h1 := generic j q e 0
      rw [Int.cast_zero] at h1
      exact ⟨hq.sq.1.lt_of_ne' h1.1, hq.sq.2.lt_of_ne' h1.2⟩
    have same : k m = k n ∧ z = z' := by
      rcases le_total (k m : ℕ) (k n) with hle | hle
      · obtain ⟨h1, h2⟩ := sector_unique hζ hle (k n).isLt hz hz' (pos _ _ hz ez)
          (pos _ _ hz' ez') (ez.trans ez'.symm)
        exact ⟨Fin.ext h1, h2⟩
      · obtain ⟨h1, h2⟩ := sector_unique hζ hle (k m).isLt hz' hz (pos _ _ hz' ez')
          (pos _ _ hz ez) (ez'.trans ez.symm)
        exact ⟨(Fin.ext h1).symm, h2.symm⟩
    obtain ⟨hk, rfl⟩ := same
    have cov (i : ℕ) (hb : z ^ 2 ∈ Box (x i) (y i) i) :
        Covers (x i) (y i) i ⌊(z ^ 2).re⌋₊ ⌊(z ^ 2).im⌋₊ := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb
      have g1 := (generic _ z ez ((x i + i : ℕ) : ℤ)).1
      have g2 := (generic _ z ez ((y i + i : ℕ) : ℤ)).2
      refine ⟨Nat.le_floor h1, (Nat.floor_lt hz.sq.1).mpr ?_, Nat.le_floor h3,
        (Nat.floor_lt hz.sq.2).mpr ?_⟩
      · exact lt_of_le_of_ne (by exact_mod_cast h2) (by exact_mod_cast g1)
      · exact lt_of_le_of_ne (by exact_mod_cast h4) (by exact_mod_cast g2)
    exact hmn ((h (k m) _ _).unique ⟨hm, rfl, cov m hzb⟩ ⟨hn, hk.symm, cov n hzb'⟩)

end SquareTilings
