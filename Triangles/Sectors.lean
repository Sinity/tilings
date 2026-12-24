module

public import MoreTilings.Quadrant
public import Triangles.Cells
import Mathlib.Tactic

/-!
# Any one side once

The sides of a triangle of side `m`, each prolonged beyond one corner, divide the outside into
three sectors of 120 degrees. In oblique coordinates a sector is a quarter-plane, and a square in
it, cut in two, gives two triangles of the same side. So a tiling of three quarter-planes with
one square of each side except `m` gives a tiling of the plane by triangles.
-/

@[expose] public section

namespace Triangles
open Finset

/-- The first coordinate of the cell `(e, i, j)` in sector `s`. The sectors go over into each
other by the rotation `(e, i, j) ↦ (e, j, m - (i + j + 1 + e))`. -/
def secU (m : ℕ) (s : Fin 3) (e i j : ℤ) : ℤ := ![-1 - i, i + j + e - m, -1 - j] s

/-- The second coordinate of the cell `(e, i, j)` in sector `s`. -/
def secV (m : ℕ) (s : Fin 3) (e i j : ℤ) : ℤ := ![j, i, m - (i + j + 1 + e)] s

/-- Position of the triangle that points up, for the square of side `n` at `(x, y)` in
sector `s`. -/
def upAt (m : ℕ) (s : Fin 3) (n : ℕ) (x y : ℤ) : ℤ × ℤ :=
  ![(-x - n, y), (y, m + x - y), (m + x - y, -x - n)] s

/-- Position of the triangle that points down, for the square of side `n` at `(x, y)` in
sector `s`. -/
def downAt (m : ℕ) (s : Fin 3) (n : ℕ) (x y : ℤ) : ℤ × ℤ :=
  ![(-x, y + n), (y + n, m + x - y), (m + x - y, -x)] s

variable {m n : ℕ} {e i j : ℤ}

/-- The two triangles are the halves of the square. -/
theorem sector_iff (he : e = 0 ∨ e = 1) (s : Fin 3) (d : Bool) (x y : ℤ) :
    (if d then DownHas (downAt m s n x y).1 (downAt m s n x y).2 n e i j
      else UpHas (upAt m s n x y).1 (upAt m s n x y).2 n e i j) ↔
    ((x ≤ secU m s e i j ∧ secU m s e i j < x + n) ∧
      (y ≤ secV m s e i j ∧ secV m s e i j < y + n)) ∧
      (d = true ↔ y - x < secV m s e i j - secU m s e i j + e) := by
  fin_cases s <;> cases d <;>
    simp [DownHas, UpHas, downAt, upAt, secU, secV] <;> omega

/-- A cell outside the triangle of side `m` lies in exactly one sector, a cell inside in none. -/
theorem sector_cases (hm : 1 ≤ m) (he : e = 0 ∨ e = 1) :
    (UpHas 0 0 m e i j ∧ ∀ s, ¬(0 ≤ secU m s e i j ∧ 0 ≤ secV m s e i j)) ∨
    (¬UpHas 0 0 m e i j ∧ ∃! s, 0 ≤ secU m s e i j ∧ 0 ≤ secV m s e i j) := by
  simp only [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ]
  simp [UpHas, secU, secV]
  omega

/-- **Theorem 3.** For every `m ≥ 1` the plane can be tiled by equilateral triangles so that the
side `m` occurs once, pointing up, and every other side `n ≥ 1` twice. -/
theorem exists_side_once (hm : 1 ≤ m) :
    ∃ p q : ℕ → ℂ, Tiling {n | 1 ≤ n} ({n | 1 ≤ n} \ {m}) p q := by
  let f : ℕ → ℕ∞ := fun n => if n = m then 0 else 1
  have copy : ∀ n, 1 ≤ n → n ≠ m → MoreTilings.IsCopy f (n, 0) := fun n hn h => by
    simp [MoreTilings.IsCopy, f, hn, h]
  obtain ⟨N₂, hN₂⟩ := MoreTilings.half_power_le
  obtain ⟨k, x, y, h⟩ := MoreTilings.finite_quarter_planes_multiplicity 3 (by norm_num) f
    ⟨max 4 N₂, fun N hN' => by
      obtain ⟨hN, hN2⟩ := max_le_iff.mp hN'
      have h₁ : #{n ∈ Icc 1 N | f n = 0} ≤ 1 := card_le_one.2 fun a ha b hb => by
        have ha := (mem_filter.1 ha).2
        have hb := (mem_filter.1 hb).2
        simp only [f, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at ha hb
        rw [ha, hb]
      have h₂ : (2 : ℝ) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) := calc
        (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        _ ≤ (4 : ℝ) ^ ((97 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (N : ℝ) ^ ((97 : ℝ) / 100) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN) (by norm_num)
      have h₃ : (#{n ∈ Icc 1 N | f n = 0} : ℝ) ≤ 1 := by exact_mod_cast h₁
      exact le_trans (by linarith) (hN₂ N hN2)⟩
  let p : ℕ → ℤ × ℤ := fun n =>
    if n = m then (0, 0) else upAt m (k (n, 0)) n (x (n, 0)) (y (n, 0))
  let q : ℕ → ℤ × ℤ := fun n => downAt m (k (n, 0)) n (x (n, 0)) (y (n, 0))
  refine ⟨_, _, Tiling.of_grid (p := p) (q := q) (fun n hn => hn) (fun n hn => hn.1)
    fun e i j he => ?_⟩
  -- the triangle `(d, n)` contains the cell
  let Has : Bool × ℕ → Prop := fun t =>
    if t.1 then t.2 ∈ {n | 1 ≤ n} \ {m} ∧ DownHas (q t.2).1 (q t.2).2 t.2 e i j
      else t.2 ∈ {n | 1 ≤ n} ∧ UpHas (p t.2).1 (p t.2).2 t.2 e i j
  change ∃! t, Has t
  have center : ∀ d, Has (d, m) ↔ d = false ∧ UpHas 0 0 m e i j := fun d => by
    cases d <;> simp [Has, p, hm]
  have other : ∀ d n, n ≠ m → (Has (d, n) ↔ 1 ≤ n ∧
      ((x (n, 0) ≤ secU m (k (n, 0)) e i j ∧ secU m (k (n, 0)) e i j < x (n, 0) + n) ∧
        (y (n, 0) ≤ secV m (k (n, 0)) e i j ∧ secV m (k (n, 0)) e i j < y (n, 0) + n)) ∧
        (d = true ↔ (y (n, 0) : ℤ) - x (n, 0) <
          secV m (k (n, 0)) e i j - secU m (k (n, 0)) e i j + e)) := fun d n hn => by
    refine Iff.trans ?_ (and_congr_right fun _ => sector_iff he (k (n, 0)) d _ _)
    cases d <;> simp [Has, p, q, hn]
  obtain ⟨hc, hs⟩ | ⟨hc, s, ⟨hu, hv⟩, hs⟩ := sector_cases (i := i) (j := j) hm he
  · refine ⟨(false, m), (center _).2 ⟨rfl, hc⟩, fun ⟨d, n⟩ ht => ?_⟩
    obtain rfl | hn := eq_or_ne n m
    · rw [((center d).1 ht).1]
    · obtain ⟨-, ⟨h₁, h₂⟩, -⟩ := (other d n hn).1 ht
      exact absurd ⟨by omega, by omega⟩ (hs (k (n, 0)))
  · obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le hu
    obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hv
    obtain ⟨⟨n, l⟩, ⟨hq, hk, hq'⟩, unique⟩ := h s u v
    obtain ⟨hn₁, hn, rfl⟩ : 1 ≤ n ∧ n ≠ m ∧ l = 0 := by
      by_cases hn : n = m
      · simp [MoreTilings.IsCopy, f, hn] at hq
      · simpa [MoreTilings.IsCopy, f, hn] using hq
    refine ⟨(decide ((y (n, 0) : ℤ) - x (n, 0) < v - u + e), n), (other _ n hn).2
      ⟨hn₁, ?_⟩, fun ⟨d, n'⟩ ht => ?_⟩
    · rw [hk, hu, hv]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hq'
      exact ⟨⟨by omega, by omega⟩, decide_eq_true_iff⟩
    · obtain rfl | hn' := eq_or_ne n' m
      · exact absurd ((center d).1 ht).2 hc
      · obtain ⟨hn₁', ⟨h₁, h₂⟩, hd⟩ := (other d n' hn').1 ht
        have hk' : k (n', 0) = s := hs _ ⟨by omega, by omega⟩
        simp only [hk', hu, hv] at h₁ h₂ hd
        have := unique (n', 0) ⟨copy n' hn₁' hn', hk', by omega, by omega, by omega, by omega⟩
        obtain rfl : n' = n := congrArg Prod.fst this
        refine Prod.ext ?_ rfl
        rw [Bool.eq_iff_iff, hd, decide_eq_true_iff]

end Triangles
