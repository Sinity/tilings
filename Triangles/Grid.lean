module

public import SquareTilings.Doubling
import Mathlib.Tactic

/-!
# Infinitely many sides once: the construction in the triangular grid

A triangle of side `L` that points up is extended to one of side `3 L`: add a new triangle of side
`2 L`, and fill the remaining parallelogram with sides `2 L` and `L` by halved squares of new
sides, among them the smallest unused one. The side `2 L` then occurs once. The three
rotations of this step alternate, so the triangles grow over the whole plane.

A cell `(e, i, j)` of the triangular grid is a half of the unit square with lower left corner
`(i, j)` in oblique coordinates: the lower left half, which points up, if `e = 0`, and the
upper right half, which points down, if `e = 1`.
-/

@[expose] public section

namespace Triangles
open Finset SquareTilings

/-- The triangle of side `n` that points up, with lower left corner `(a, b)`, contains the cell. -/
def UpHas (a b : ℤ) (n : ℕ) (e i j : ℤ) : Prop := a ≤ i ∧ b ≤ j ∧ i + j + 1 + e ≤ a + b + n

/-- The triangle of side `n` that points down, with upper right corner `(a, b)`, contains the
cell. -/
def DownHas (a b : ℤ) (n : ℕ) (e i j : ℤ) : Prop := i < a ∧ j < b ∧ a + b ≤ i + j + e + n

/-- Finitely many triangles: one that points up for each side in `U`, at `p`, and one that points
down for each side in `U` but not in `O`, at `q`. -/
structure Patch where
  U : Finset ℕ
  O : Finset ℕ
  (p q : ℕ → ℤ × ℤ)

/-- The triangle of side `n` in the patch, which points down if `d` is true, contains the cell. -/
def Patch.Has (s : Patch) (d : Bool) (n : ℕ) (e i j : ℤ) : Prop :=
  n ∈ s.U ∧ if d then n ∉ s.O ∧ DownHas (s.q n).1 (s.q n).2 n e i j
    else UpHas (s.p n).1 (s.p n).2 n e i j

/-- The patch fills the triangle of side `L` that points up, with lower left corner `(a, b)`. -/
structure Patch.Fills (s : Patch) (a b : ℤ) (L : ℕ) : Prop where
  sides : ∀ n ∈ s.U, 1 ≤ n ∧ n ≤ L
  once : s.O ⊆ s.U
  sub : ∀ {d n e i j}, e = 0 ∨ e = 1 → s.Has d n e i j → UpHas a b L e i j
  ex : ∀ {e i j}, e = 0 ∨ e = 1 → UpHas a b L e i j → ∃ d n, s.Has d n e i j
  uniq : ∀ {d n d' n' e i j}, e = 0 ∨ e = 1 → s.Has d n e i j → s.Has d' n' e i j →
    d = d' ∧ n = n'

/-- `s'` contains the triangles of `s` at the same places, and no more of these sides. -/
def Patch.Extends (s s' : Patch) : Prop :=
  s.U ⊆ s'.U ∧ ∀ n ∈ s.U, s'.p n = s.p n ∧ s'.q n = s.q n ∧ (n ∈ s'.O ↔ n ∈ s.O)

theorem Patch.Extends.trans {s t u : Patch} (h : s.Extends t) (h' : t.Extends u) :
    s.Extends u := by
  refine ⟨h.1.trans h'.1, fun n hn => ?_⟩
  have h₁ := h.2 n hn
  have h₂ := h'.2 n (h.1 hn)
  exact ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

theorem Patch.Extends.has {s t : Patch} (h : s.Extends t) {d : Bool} {n : ℕ} {e i j : ℤ}
    (hs : s.Has d n e i j) : t.Has d n e i j := by
  obtain ⟨h₁, h₂, h₃⟩ := h.2 n hs.1
  refine ⟨h.1 hs.1, ?_⟩
  have := hs.2
  cases d <;> simp_all

/-! ### Rotation -/

/-- Rotation by 120 degrees. With `k = -(i + j + 1 + e)` it takes the cell `(e, i, j)` to
`(e, j, k)`. -/
def Patch.rot (s : Patch) : Patch where
  U := s.U
  O := s.O
  p n := ((s.p n).2, -((s.p n).1 + (s.p n).2 + n))
  q n := ((s.q n).2, n - ((s.q n).1 + (s.q n).2))

theorem Patch.rot_has {s : Patch} {d : Bool} {n : ℕ} {e i j : ℤ} :
    s.rot.Has d n e j (-(i + j + 1 + e)) ↔ s.Has d n e i j := by
  cases d
  · simp only [Patch.Has, Patch.rot, UpHas, Bool.false_eq_true, ite_false]
    exact and_congr_right fun _ => by omega
  · simp only [Patch.Has, Patch.rot, DownHas, ite_true]
    exact and_congr_right fun _ => and_congr_right fun _ => by omega

theorem Patch.Fills.rot {s : Patch} {a b : ℤ} {L : ℕ} (h : s.Fills a b L) :
    s.rot.Fills b (-(a + b + L)) L where
  sides := h.sides
  once := h.once
  sub {d n e i j} he hs := by
    have e₁ : j = -(-(i + j + 1 + e) + i + 1 + e) := by omega
    rw [e₁, Patch.rot_has] at hs
    have := h.sub he hs
    simp only [UpHas] at *
    omega
  ex {e i j} he hs := by
    have e₁ : j = -(-(i + j + 1 + e) + i + 1 + e) := by omega
    obtain ⟨d, n, hd⟩ := h.ex (i := -(i + j + 1 + e)) (j := i) he
      (by simp only [UpHas] at *; omega)
    refine ⟨d, n, ?_⟩
    rw [e₁]
    exact Patch.rot_has.2 hd
  uniq {d n d' n' e i j} he h₁ h₂ := by
    have e₁ : j = -(-(i + j + 1 + e) + i + 1 + e) := by omega
    rw [e₁, Patch.rot_has] at h₁ h₂
    exact h.uniq he h₁ h₂

theorem Patch.rot_rot_rot (s : Patch) : s.rot.rot.rot = s := by
  obtain ⟨U, O, p, q⟩ := s
  simp only [Patch.rot, Patch.mk.injEq, true_and]
  constructor <;> funext n <;> ext <;> simp only <;> ring

theorem Patch.Extends.rot {s t : Patch} (h : s.Extends t) : s.rot.Extends t.rot := by
  refine ⟨h.1, fun n hn => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.2 n hn
  exact ⟨by simp only [Patch.rot, h₁], by simp only [Patch.rot, h₂], h₃⟩

/-! ### One extension -/

/-- A square of the board `[0, 2 L] × [0, L]` becomes a parallelogram with two sides of the
triangular grid, cut into two triangles. Every cell of these triangles comes from a cell of the
square, and `j` tells which of the triangles contains it. -/
theorem half_square {d : Bool} {a b e i j : ℤ} {L n X Y : ℕ} (he : e = 0 ∨ e = 1) (hn : 1 ≤ n)
    (hX : X + n ≤ 2 * L) (hY : Y + n ≤ L)
    (h : if d then DownHas (a - 2 * L + X + n) (b + 2 * L + Y - X) n e i j
      else UpHas (a - 2 * L + X) (b + 2 * L + Y - X) n e i j) :
    (a - 2 * L ≤ i ∧ a + b ≤ i + j + e) ∧ (i < a ∧ i + j + e < a + b + L) ∧
      Covers X Y n (i - (a - 2 * L)).toNat (i + j + e - (a + b)).toNat ∧
      (d = true ↔ j < b + 2 * L + Y - X) := by
  cases d
  · simp only [Bool.false_eq_true, ite_false, UpHas] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    omega
  · simp only [ite_true, DownHas] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    simp only [true_iff]
    omega

set_option maxHeartbeats 800000 in
-- many cases, all linear arithmetic
/-- Extend to the left, with given tilings of the two squares that make up the parallelogram. -/
theorem extend_left {s : Patch} {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hs : s.Fills a b L)
    {S : Fin 2 → Finset ℕ} (hS : ∀ c, TilesRect L L (S c))
    (hd : ∀ c c' x, x ∈ S c → x ∈ S c' → c = c') (hU : ∀ c, ∀ x ∈ S c, x ∉ s.U)
    (hlt : ∀ c, ∀ x ∈ S c, x < L) :
    ∃ s' : Patch, s'.Fills (a - 2 * L) b (3 * L) ∧ s.Extends s' ∧
      s'.U = s.U ∪ insert (2 * L) (S 0 ∪ S 1) ∧ s'.O = insert (2 * L) s.O := by
  classical
  obtain ⟨_, x, y, hb, hc⟩ := glue (fun c : Fin 2 => c.val * L) (fun _ => 0) (fun _ => ()) hS hd
  let N := S 0 ∪ S 1
  have hN : ∀ n, n ∈ N ↔ ∃ c, n ∈ S c := fun n => by simp [N, Fin.exists_fin_two]
  have hNU : ∀ n ∈ N, n ∉ s.U := fun n hn => by
    obtain ⟨c, hc⟩ := (hN n).1 hn
    exact hU c n hc
  have hNL : ∀ n ∈ N, n < L := fun n hn => by
    obtain ⟨c, hc⟩ := (hN n).1 hn
    exact hlt c n hc
  have h2U : 2 * L ∉ s.U := fun h => by have := (hs.sides _ h).2; omega
  have h2N : 2 * L ∉ N := fun h => by have := hNL _ h; omega
  -- the squares lie in the board `[0, 2 L] × [0, L]` and cover each cell of it once
  have board : ∀ n ∈ N, 1 ≤ n ∧ x n + n ≤ 2 * L ∧ y n + n ≤ L := by
    intro n hn
    obtain ⟨c, hcn⟩ := (hN n).1 hn
    obtain ⟨h₁, -, h₂, h₃, h₄, h₅⟩ := hb c n hcn
    fin_cases c <;> simp at h₂ h₃ h₅ <;> omega
  have cover : ∀ u v : ℕ, u < 2 * L → v < L → ∃ n ∈ N, Covers (x n) (y n) n u v := by
    intro u v hu hv
    by_cases h : u < L
    · obtain ⟨n, ⟨hn, hn'⟩, -⟩ := hc 0 u v (by simp) (by simpa) (by simp) (by simpa)
      exact ⟨n, (hN n).2 ⟨0, hn⟩, hn'⟩
    · obtain ⟨n, ⟨hn, hn'⟩, -⟩ := hc 1 u v (by simp; omega) (by simp; omega) (by simp) (by simpa)
      exact ⟨n, (hN n).2 ⟨1, hn⟩, hn'⟩
  have unique : ∀ m ∈ N, ∀ n ∈ N, ∀ u v : ℕ, Covers (x m) (y m) m u v →
      Covers (x n) (y n) n u v → m = n := by
    intro m hm n hn u v hmu hnu
    obtain ⟨c, hcm⟩ := (hN m).1 hm
    obtain ⟨c', hcn⟩ := (hN n).1 hn
    have b₁ := hb c m hcm
    have b₂ := hb c' n hcn
    have e : c = c' := by
      simp only [Covers] at hmu hnu
      fin_cases c <;> fin_cases c' <;> simp at b₁ b₂ ⊢ <;> omega
    subst e
    simp only [Covers] at hmu hnu
    exact (hc c u v (by omega) (by omega) (by omega) (by omega)).unique ⟨hcm, hmu⟩ ⟨hcn, hnu⟩
  let s' : Patch :=
    { U := s.U ∪ insert (2 * L) N
      O := insert (2 * L) s.O
      p := fun n => if n ∈ s.U then s.p n else if n = 2 * L then (a - 2 * L, b)
        else (a - 2 * L + x n, b + 2 * L + y n - x n)
      q := fun n => if n ∈ s.U then s.q n else (a - 2 * L + x n + n, b + 2 * L + y n - x n) }
  have ext : s.Extends s' := by
    refine ⟨subset_union_left, fun n hn => ⟨by simp [s', hn], by simp [s', hn], ?_⟩⟩
    have : n ≠ 2 * L := fun h => h2U (h ▸ hn)
    simp [s', this]
  -- the three kinds of triangles
  have kinds : ∀ {d n e i j}, s'.Has d n e i j → s.Has d n e i j ∨
      (d = false ∧ n = 2 * L ∧ UpHas (a - 2 * L) b (2 * L) e i j) ∨
      (n ∈ N ∧ if d then DownHas (a - 2 * L + x n + n) (b + 2 * L + y n - x n) n e i j
        else UpHas (a - 2 * L + x n) (b + 2 * L + y n - x n) n e i j) := by
    rintro d n e i j ⟨hn, h⟩
    by_cases hU' : n ∈ s.U
    · left
      obtain ⟨h₁, h₂, h₃⟩ := ext.2 n hU'
      refine ⟨hU', ?_⟩
      cases d <;> simp_all
    · right
      by_cases h2 : n = 2 * L
      · left
        subst h2
        cases d
        · exact ⟨rfl, rfl, by simpa [s', hU'] using h⟩
        · simp [s'] at h
      · right
        have hnN : n ∈ N := by simpa [s', hU', h2] using hn
        refine ⟨hnN, ?_⟩
        cases d
        · simpa [s', hU', h2] using h
        · simpa [s', hU'] using h.2
  -- a cell of a half square lies in the square
  have half : ∀ {d n e i j}, e = 0 ∨ e = 1 → n ∈ N →
      (if d then DownHas (a - 2 * L + x n + n) (b + 2 * L + y n - x n) n e i j
        else UpHas (a - 2 * L + x n) (b + 2 * L + y n - x n) n e i j) →
      (a - 2 * L ≤ i ∧ a + b ≤ i + j + e) ∧ (i < a ∧ i + j + e < a + b + L) ∧
      Covers (x n) (y n) n (i - (a - 2 * L)).toNat (i + j + e - (a + b)).toNat ∧
      (d = true ↔ j < b + 2 * L + y n - x n) := by
    intro d n e i j he hn h
    have := board n hn
    exact half_square he this.1 this.2.1 this.2.2 h
  refine ⟨s', ⟨?_, ?_, ?_, ?_, ?_⟩, ext, rfl, rfl⟩
  · intro n hn
    simp only [s', mem_union, mem_insert] at hn
    rcases hn with hn | rfl | hn
    · have := hs.sides n hn; omega
    · omega
    · have := board n hn; omega
  · exact insert_subset (by simp [s']) (hs.once.trans subset_union_left)
  · intro d n e i j he h
    rcases kinds h with h | ⟨-, -, h⟩ | ⟨hn, h⟩
    · have := hs.sub he h
      simp only [UpHas] at *; push_cast; omega
    · simp only [UpHas] at *; push_cast at *; omega
    · have h₁ := half he hn h
      have := board n hn
      cases d <;> simp only [UpHas, DownHas, ite_true, Bool.false_eq_true, ite_false] at * <;>
        push_cast <;> omega
  · intro e i j he h
    simp only [UpHas] at h
    push_cast at h
    by_cases h₁ : a ≤ i
    · obtain ⟨d, n, hn⟩ := hs.ex (i := i) (j := j) he (by simp only [UpHas]; omega)
      exact ⟨d, n, ext.has hn⟩
    by_cases h₂ : i + j + 1 + e ≤ a + b
    · refine ⟨false, 2 * L, by simp [s'], ?_⟩
      simp [s', h2U, UpHas]
      omega
    obtain ⟨n, hn, hcov⟩ := cover (i - (a - 2 * L)).toNat (i + j + e - (a + b)).toNat
      (by omega) (by omega)
    have hnU := hNU n hn
    have hn2 : n ≠ 2 * L := fun h => h2N (h ▸ hn)
    have hn' : n ∈ s'.U := by simp [s', hn]
    simp only [Covers] at hcov
    by_cases h₃ : j < b + 2 * L + y n - x n
    · have hO : n ∉ s.O := fun h => hnU (hs.once h)
      refine ⟨true, n, hn', ?_⟩
      simp [s', hnU, hn2, hO, DownHas]
      omega
    · refine ⟨false, n, hn', ?_⟩
      simp [s', hnU, hn2, UpHas]
      omega
  · intro d n d' n' e i j he h h'
    rcases kinds h with h | ⟨hd₁, hn₁, h⟩ | ⟨hn, h⟩ <;>
      rcases kinds h' with h' | ⟨hd₂, hn₂, h'⟩ | ⟨hn', h'⟩
    · exact hs.uniq he h h'
    · have := hs.sub he h
      simp only [UpHas] at *; push_cast at *; omega
    · have := hs.sub he h
      have := half he hn' h'
      simp only [UpHas] at *; omega
    · have := hs.sub he h'
      simp only [UpHas] at *; push_cast at *; omega
    · exact ⟨hd₁.trans hd₂.symm, hn₁.trans hn₂.symm⟩
    · have := half he hn' h'
      simp only [UpHas] at *; push_cast at *; omega
    · have := hs.sub he h'
      have := half he hn h
      simp only [UpHas] at *; omega
    · have := half he hn h
      simp only [UpHas] at *; push_cast at *; omega
    · obtain ⟨-, -, c₁, e₁⟩ := half he hn h
      obtain ⟨-, -, c₂, e₂⟩ := half he hn' h'
      obtain rfl := unique n hn n' hn' _ _ c₁ c₂
      exact ⟨Bool.eq_iff_iff.2 (e₁.trans e₂.symm), rfl⟩

/-! ### Growth -/

/-- `s'` extends `s` by few triangles, one new side occurs once, and the smallest side
that was not used is used now. -/
structure Patch.Step (s s' : Patch) (L : ℕ) : Prop where
  ext : s.Extends s'
  card : (s'.U.card : ℝ) ≤ s.U.card + 131 * (L : ℝ) ^ ((1 : ℝ) / 100)
  once : s'.O.card = s.O.card + 1
  next : ∀ n, 1 ≤ n → (∀ i, 1 ≤ i → i < n → i ∈ s.U) → n ∈ s'.U

theorem exists_step_left : ∃ N₀ : ℕ, ∀ {L A : ℕ}, N₀ ≤ L → 1 ≤ L → (4 * A) ^ 25 ≤ L ^ 24 →
    ∀ {s : Patch} {a b : ℤ}, s.Fills a b L →
    (s.U.card : ℝ) + 130 * (L : ℝ) ^ ((1 : ℝ) / 100) ≤ A * (L : ℝ) ^ ((1 : ℝ) / 100) →
    ∃ s', s'.Fills (a - 2 * L) b (3 * L) ∧ s.Step s' L := by
  classical
  obtain ⟨N₀, H⟩ := many_squares
  refine ⟨N₀, ?_⟩
  intro L A hN₀ hL hA s a b hs hcard
  have hroom := budget hL hA
  have hroot := one_le_root hL
  have hLle : (L : ℝ) ^ ((97 : ℝ) / 100) ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL : (1 : ℝ) ≤ L)
      (by norm_num : (97 : ℝ) / 100 ≤ 1)
  push_cast at hroom
  -- the smallest unused side `m`
  have hex : ∃ i, 1 ≤ i ∧ i ∉ s.U := by
    by_contra! h
    have := card_le_card (s := Icc 1 (s.U.card + 1)) fun i hi => h i (mem_Icc.mp hi).1
    simp at this
  obtain ⟨m, hm1, hmU, hmin⟩ : ∃ m, 1 ≤ m ∧ m ∉ s.U ∧ ∀ i, 1 ≤ i → i < m → i ∈ s.U :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i h1 h2 =>
      by_contra fun h => Nat.find_min hex h2 ⟨h1, h⟩⟩
  have hmcard : m ≤ s.U.card + 1 := by
    have : Icc 1 (m - 1) ⊆ s.U := fun i hi => by
      have := mem_Icc.mp hi
      exact hmin i this.1 (by omega)
    have := card_le_card this
    rw [Nat.card_Icc] at this
    omega
  have hmL : 4 * m ≤ L := by
    have h1 : (m : ℝ) ≤ s.U.card + 1 := by exact_mod_cast hmcard
    have h2 : (4 * m : ℝ) ≤ L := by nlinarith
    exact_mod_cast h2
  have ha0 : 0 ≤ (A : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 100) := by positivity
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := H 1 L L (by simp) le_rfl hN₀ hL (κ := Fin 2) {m} s.U
    (by simp) (by simpa using ⟨hm1, hmL⟩) (by
      rw [Fintype.card_fin, Nat.cast_one, one_pow, mul_one]
      push_cast
      linarith)
  have hSU : ∀ c, ∀ x ∈ S c, x ∉ s.U := fun c x hx => by
    rcases h3 c x hx with h | h
    · exact mem_singleton.mp h ▸ hmU
    · exact h.1
  obtain ⟨s', g₁, g₂, g₃, g₄⟩ := extend_left hL hs h1 h6 hSU fun c x hx => (h4 c x hx).2
  refine ⟨s', g₁, g₂, ?_, ?_, ?_⟩
  · have c₁ : s'.U.card ≤ s.U.card + ((S 0).card + (S 1).card + 1) := by
      rw [g₃]
      refine (card_union_le _ _).trans (Nat.add_le_add_left ((card_insert_le _ _).trans ?_) _)
      exact Nat.add_le_add_right (card_union_le _ _) 1
    have c₂ : (s'.U.card : ℝ) ≤ s.U.card + ((S 0).card + (S 1).card + 1) := by exact_mod_cast c₁
    rw [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_one, one_pow, mul_one] at h5
    push_cast at h5
    linarith
  · rw [g₄, card_insert_of_notMem]
    intro h
    have := (hs.sides _ (hs.once h)).2
    omega
  · intro n hn hall
    by_cases hnU : n ∈ s.U
    · exact g₂.1 hnU
    · have hnm : n = m := by
        rcases lt_trichotomy n m with h | h | h
        · exact absurd (hmin n hn h) hnU
        · exact h
        · exact absurd (hall m hm1 h) hmU
      obtain ⟨c, hc⟩ := h2 m (mem_singleton_self m)
      rw [hnm, g₃]
      fin_cases c <;> simp_all

/-- A step does not change under rotation. -/
theorem Patch.Step.rot {s t : Patch} {L : ℕ} (h : s.Step t L) : s.rot.Step t.rot L :=
  ⟨h.ext.rot, h.card, h.once, h.next⟩

/-- Three steps, one in each direction. The triangle grows on all sides. -/
theorem exists_three_steps : ∃ N₀ : ℕ, ∀ {L A : ℕ}, N₀ ≤ L → 1 ≤ L → (4 * A) ^ 25 ≤ L ^ 24 →
    ∀ {s : Patch} {a b : ℤ}, s.Fills a b L →
    (s.U.card : ℝ) + 393 * ((27 * L : ℕ) : ℝ) ^ ((1 : ℝ) / 100)
      ≤ A * (L : ℝ) ^ ((1 : ℝ) / 100) →
    ∃ s', s'.Fills (a - 2 * L) (b - 6 * L) (27 * L) ∧ s.Extends s' ∧
      (s'.U.card : ℝ) ≤ s.U.card + 393 * ((27 * L : ℕ) : ℝ) ^ ((1 : ℝ) / 100) ∧
      s.O.card < s'.O.card ∧ ∀ n, 1 ≤ n → (∀ i, 1 ≤ i → i < n → i ∈ s.U) → n ∈ s'.U := by
  obtain ⟨N₀, H⟩ := exists_step_left
  refine ⟨N₀, ?_⟩
  intro L A hN hL hA s a b hs hcard
  have mono : ∀ {k l : ℕ}, k ≤ l → (k : ℝ) ^ ((1 : ℝ) / 100) ≤ (l : ℝ) ^ ((1 : ℝ) / 100) :=
    fun h => Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num)
  have m₁ := mono (show L ≤ 3 * L by omega)
  have m₂ := mono (show 3 * L ≤ 3 * (3 * L) by omega)
  have m₃ := mono (show 3 * (3 * L) ≤ 27 * L by omega)
  have pw : ∀ k, L ≤ k → (4 * A) ^ 25 ≤ k ^ 24 := fun k hk =>
    hA.trans (Nat.pow_le_pow_left hk 24)
  have am : ∀ k : ℕ, L ≤ k → (A : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 100) ≤ A * (k : ℝ) ^ ((1 : ℝ) / 100) :=
    fun k hk => mul_le_mul_of_nonneg_left (mono hk) (Nat.cast_nonneg _)
  have pos : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 100) := by positivity
  obtain ⟨t, ht, st⟩ := H hN hL hA hs (by linarith)
  have ct := st.card
  obtain ⟨u, hu, su⟩ := H (L := 3 * L) (by omega) (by omega) (pw _ (by omega)) ht.rot (by
    change (t.U.card : ℝ) + _ ≤ _
    linarith [am (3 * L) (by omega)])
  have cu : (u.U.card : ℝ) ≤ t.U.card + _ := su.card
  have hu' := hu.rot.rot
  have su' := su.rot.rot
  rw [Patch.rot_rot_rot] at su'
  obtain ⟨v, hv, sv⟩ := H (L := 3 * (3 * L)) (by omega) (by omega) (pw _ (by omega)) hu'.rot.rot
    (by
      change (u.U.card : ℝ) + _ ≤ _
      linarith [am (3 * (3 * L)) (by omega)])
  have cv : (v.U.card : ℝ) ≤ u.U.card + _ := sv.card
  have hv' := hv.rot
  have sv' := sv.rot
  rw [Patch.rot_rot_rot] at sv'
  refine ⟨v.rot, ?_, (st.ext.trans su'.ext).trans sv'.ext, ?_, ?_, ?_⟩
  · convert hv' using 1 <;> push_cast <;> ring
  · change (v.U.card : ℝ) ≤ _
    linarith
  · have h₁ := st.once
    have h₂ := su'.once
    have h₃ := sv'.once
    omega
  · exact fun n hn h => sv'.ext.1 (su'.ext.1 (st.next n hn h))

/-- A sequence of patches that grow over the whole plane. -/
theorem exists_patches : ∃ (f : ℕ → Patch) (a b : ℕ → ℤ) (L : ℕ → ℕ),
    (∀ j, (f j).Fills (a j) (b j) (L j) ∧ a j ≤ -j ∧ b j ≤ -j ∧ (j : ℤ) ≤ a j + b j + L j) ∧
    (∀ j, (f j).Extends (f (j + 1))) ∧ (∀ j, j ≤ (f j).O.card) ∧
    ∀ j i, 1 ≤ i → i ≤ j → i ∈ (f j).U := by
  classical
  obtain ⟨N₀, H⟩ := exists_three_steps
  let K : ℕ := 4 * 786 + N₀
  let M : ℕ := 9 * K ^ 2
  have hK : 1 ≤ K := by simp only [K]; omega
  have hKM : K ≤ M :=
    (Nat.le_self_pow (by norm_num) K).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  let W (j : ℕ) : ℕ := 27 ^ j * M
  have hMW (j : ℕ) : M ≤ W j := Nat.le_mul_of_pos_left _ (by positivity)
  have hWN (j : ℕ) : N₀ ≤ W j := by have := hMW j; simp only [K] at hKM; omega
  have hW1 (j : ℕ) : 1 ≤ W j := by have := hMW j; omega
  have hWW (j : ℕ) : W (j + 1) = 27 * W j := by simp only [W]; ring
  let e (j : ℕ) : ℝ := (W j : ℝ) ^ ((1 : ℝ) / 100)
  have he (j : ℕ) : 1 ≤ e j := one_le_root (hW1 j)
  have hee (j : ℕ) : e (j + 1) ≤ 2 * e j := by
    have h27 : ((27 : ℝ)) ^ ((1 : ℝ) / 100) ≤ 2 := by
      calc (27 : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
    simp only [e, hWW]
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h27) (by positivity)
  have hmono (j : ℕ) : e j ≤ e (j + 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by rw [hWW]; omega)) (by norm_num)
  have room (j : ℕ) : (4 * (786 * (j + 2))) ^ 25 ≤ W j ^ 24 := by
    have h₁ : 4 * (786 * (j + 2)) ≤ K * (j + 2) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by simp only [K]; omega)
    have h₂ : 2 ^ j * (9 * K ^ 2) ≤ W j :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) j)
    exact (Nat.pow_le_pow_left h₁ 25).trans
      ((doubling_room K j hK).trans (Nat.pow_le_pow_left h₂ 24))
  let I (j : ℕ) (s : Patch × ℤ × ℤ) : Prop := s.1.Fills s.2.1 s.2.2 (W j) ∧ s.2.1 ≤ -j ∧
    s.2.2 ≤ -j ∧ (j : ℤ) ≤ s.2.1 + s.2.2 + W j ∧ (s.1.U.card : ℝ) ≤ 393 * (j + 1) * e j ∧
    j ≤ s.1.O.card ∧ ∀ i, 1 ≤ i → i ≤ j → i ∈ s.1.U
  -- one triangle
  let s₀ : Patch := ⟨{W 0}, {W 0}, fun _ => (0, 0), fun _ => (0, 0)⟩
  have has₀ : ∀ d n e i j, s₀.Has d n e i j ↔ d = false ∧ n = W 0 ∧ UpHas 0 0 (W 0) e i j := by
    intro d n e i j
    cases d
    · simp only [Patch.Has, s₀, mem_singleton, Bool.false_eq_true, ite_false, true_and]
      exact and_congr_right fun h => by rw [h]
    · simp only [Patch.Has, s₀, mem_singleton, ite_true]
      tauto
  have start : I 0 (s₀, 0, 0) := by
    refine ⟨⟨?_, Subset.refl _, ?_, ?_, ?_⟩, by simp, by simp, by simp, ?_, by simp, ?_⟩
    · intro n hn
      rw [mem_singleton.1 hn]
      exact ⟨hW1 0, le_rfl⟩
    · exact fun _ h => ((has₀ _ _ _ _ _).1 h).2.2
    · exact fun _ h => ⟨false, W 0, (has₀ _ _ _ _ _).2 ⟨rfl, rfl, h⟩⟩
    · intro d n d' n' e i j _ h h'
      obtain ⟨h₁, h₂, -⟩ := (has₀ _ _ _ _ _).1 h
      obtain ⟨h₃, h₄, -⟩ := (has₀ _ _ _ _ _).1 h'
      exact ⟨h₁.trans h₃.symm, h₂.trans h₄.symm⟩
    · have := he 0
      simp only [s₀, card_singleton]
      push_cast
      linarith
    · intro i h₁ h₂
      omega
  have step : ∀ j s, I j s → ∃ s', I (j + 1) s' ∧ s.1.Extends s'.1 := by
    rintro j ⟨s, a, b⟩ ⟨hs, ha, hb, hab, hcard, hO, hall⟩
    simp only at hs ha hb hab hcard hO hall
    have h₂ := hee j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e₀ := he j
    obtain ⟨s', g₁, g₂, g₃, g₄, g₅⟩ := H (A := 786 * (j + 2)) (hWN j) (hW1 j) (room j) hs (by
      rw [← hWW]
      change _ + 393 * e (j + 1) ≤ _ * e j
      push_cast
      nlinarith [mul_nonneg hj (zero_le_one.trans e₀)])
    rw [← hWW] at g₁ g₃
    change (s'.U.card : ℝ) ≤ _ + 393 * e (j + 1) at g₃
    have w := hWW j
    have w₁ := hW1 j
    refine ⟨(s', a - 2 * W j, b - 6 * W j), ⟨g₁, ?_, ?_, ?_, ?_, ?_, ?_⟩, g₂⟩
    · simp only; push_cast; omega
    · simp only; push_cast; omega
    · simp only; push_cast; omega
    · have := mul_le_mul_of_nonneg_left (hmono j) (show (0 : ℝ) ≤ 393 * (j + 1) by positivity)
      simp only
      push_cast
      linarith
    · simp only; omega
    · intro i h₁ hi
      by_cases h : i ≤ j
      · exact g₂.1 (hall i h₁ h)
      · exact g₅ i h₁ fun l hl hli => hall l hl (by omega)
  obtain ⟨f, hf⟩ := exists_seq I (fun s s' => s.1.Extends s'.1) _ start step
  exact ⟨fun j => (f j).1, fun j => (f j).2.1, fun j => (f j).2.2, W,
    fun j => ⟨(hf j).1.1, (hf j).1.2.1, (hf j).1.2.2.1, (hf j).1.2.2.2.1⟩, fun j => (hf j).2,
    fun j => (hf j).1.2.2.2.2.2.1, fun j => (hf j).1.2.2.2.2.2.2⟩

/-- **Infinitely many sides once, in the grid.** Each cell lies in exactly one triangle. There is
one triangle of each side `n ≥ 1` that points up, and one that points down
unless `n` is in the infinite set `O`. -/
theorem exists_grid_tiling : ∃ (O : Set ℕ) (p q : ℕ → ℤ × ℤ), O.Infinite ∧ (∀ n ∈ O, 1 ≤ n) ∧
    ∀ e i j : ℤ, e = 0 ∨ e = 1 → ∃! t : Bool × ℕ, 1 ≤ t.2 ∧
      if t.1 then t.2 ∉ O ∧ DownHas (q t.2).1 (q t.2).2 t.2 e i j
      else UpHas (p t.2).1 (p t.2).2 t.2 e i j := by
  classical
  obtain ⟨f, a, b, L, hf, he, hO, hall⟩ := exists_patches
  have mono : ∀ {i j}, i ≤ j → (f i).Extends (f j) := by
    intro i j hij
    induction hij with
    | refl => exact ⟨Finset.Subset.refl _, fun _ _ => ⟨rfl, rfl, Iff.rfl⟩⟩
    | step _ ih => exact ih.trans (he _)
  let O : Set ℕ := {n | ∃ j, n ∈ (f j).O}
  have hOU : ∀ j, ∀ n ∈ (f j).U, n ∈ O ↔ n ∈ (f j).O := by
    refine fun j n hn => ⟨?_, fun h => ⟨j, h⟩⟩
    rintro ⟨i, hi⟩
    have h₁ := ((mono (le_max_left i j)).2 n ((hf i).1.once hi)).2.2.2 hi
    exact ((mono (le_max_right i j)).2 n hn).2.2.1 h₁
  have pos : ∀ j, ∀ n ∈ (f j).U, (f n).p n = (f j).p n ∧ (f n).q n = (f j).q n := by
    intro j n hn
    have h₁ := (mono (le_max_left n j)).2 n (hall n n ((hf j).1.sides n hn).1 le_rfl)
    have h₂ := (mono (le_max_right n j)).2 n hn
    exact ⟨h₁.1.symm.trans h₂.1, h₁.2.1.symm.trans h₂.2.1⟩
  have key : ∀ j n, n ∈ (f j).U → ∀ d e i k, ((f j).Has d n e i k ↔
      if d then n ∉ O ∧ DownHas ((f n).q n).1 ((f n).q n).2 n e i k
      else UpHas ((f n).p n).1 ((f n).p n).2 n e i k) := by
    intro j n hn d e i k
    rw [(pos j n hn).1, (pos j n hn).2, hOU j n hn]
    exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩
  refine ⟨O, fun n => (f n).p n, fun n => (f n).q n, fun fin => ?_, ?_, fun e i k h01 => ?_⟩
  · have h₁ := hO (fin.toFinset.card + 1)
    have h₂ : (f (fin.toFinset.card + 1)).O ⊆ fin.toFinset := fun n hn => by
      rw [Set.Finite.mem_toFinset]
      exact ⟨_, hn⟩
    have := card_le_card h₂
    omega
  · rintro n ⟨j, hn⟩
    exact ((hf j).1.sides n ((hf j).1.once hn)).1
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, -i ≤ j ∧ -k ≤ j ∧ i + k + 2 ≤ j :=
      ⟨(max (-i) (max (-k) (i + k + 2))).toNat, by omega⟩
    obtain ⟨hF, h₁, h₂, h₃⟩ := hf j
    obtain ⟨d, n, hn⟩ := hF.ex (i := i) (j := k) h01 (by simp only [UpHas]; omega)
    refine ⟨(d, n), ⟨(hF.sides n hn.1).1, (key j n hn.1 d e i k).1 hn⟩, ?_⟩
    rintro ⟨d', n'⟩ ⟨h, h'⟩
    simp only at h h'
    have hn' := (key n' n' (hall n' n' h le_rfl) d' e i k).2 h'
    obtain ⟨h₄, h₅⟩ := (hf (max j n')).1.uniq h01 ((mono (le_max_right j n')).has hn')
      ((mono (le_max_left j n')).has hn)
    rw [h₄, h₅]

end Triangles
