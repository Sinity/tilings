module

public import SquareTilings.Tools
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Cells

* `scale`: a tiling multiplied by an integer;
* `Cut`, `grid`: a rectangle that is cut in both directions is tiled if its cells are;
* `exists_cut`: a length is cut into three nearly equal parts such that for given primes
  `p 0, p 1, p 2` the part `i` is divisible by the two primes `p r` with `r ≠ i`;
* `fill_all`: regions are filled one after another by different squares.
-/

@[expose] public section

namespace StrongFilling

open Finset SquareTilings

theorem scale {w h p : ℕ} {S : Finset ℕ} (hp : 0 < p) (H : TilesRect w h S) :
    TilesRect (p * w) (p * h) (S.image (p * ·)) := by
  obtain ⟨x, y, h1, h2⟩ := H
  have e (m : ℕ) : p * m / p = m := Nat.mul_div_cancel_left m hp
  have cov (m u v : ℕ) : Covers (p * x m) (p * y m) (p * m) u v ↔
      Covers (x m) (y m) m (u / p) (v / p) := by
    unfold Covers
    rw [← mul_add, ← mul_add, Nat.le_div_iff_mul_le hp, Nat.le_div_iff_mul_le hp,
      Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul hp]
    simp only [mul_comm p]
  refine ⟨fun n => p * x (n / p), fun n => p * y (n / p), ?_, ?_⟩
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨h3, h4, h5⟩ := h1 m hm
    simp only [e]
    exact ⟨Nat.mul_pos hp h3, mul_add p _ _ ▸ Nat.mul_le_mul_left p h4,
      mul_add p _ _ ▸ Nat.mul_le_mul_left p h5⟩
  · intro u v hu hv
    obtain ⟨m, ⟨hm, hc⟩, huniq⟩ := h2 (u / p) (v / p) (Nat.div_lt_of_lt_mul hu)
      (Nat.div_lt_of_lt_mul hv)
    refine ⟨p * m, ⟨mem_image_of_mem _ hm, ?_⟩, ?_⟩
    · simp only [e]
      exact (cov m u v).mpr hc
    · rintro n ⟨hn, hc'⟩
      obtain ⟨m', hm', rfl⟩ := mem_image.mp hn
      simp only [e] at hc'
      rw [huniq m' ⟨hm', (cov m' u v).mp hc'⟩]

/-- The intervals of length `l i` at `o i` divide `[0, U]`. -/
def Cut {ι : Type} (U : ℕ) (o l : ι → ℕ) : Prop :=
  (∀ i, o i + l i ≤ U) ∧ (∀ t < U, ∃ i, o i ≤ t ∧ t < o i + l i) ∧
    ∀ t i j, o i ≤ t → t < o i + l i → o j ≤ t → t < o j + l j → i = j

/-- Tiled rectangles at `(px i, py i)` that divide a larger rectangle tile it. -/
theorem tile_regions {ι : Type} [Fintype ι] {W H : ℕ} {px py w h : ι → ℕ} {S : ι → Finset ℕ}
    (hin : ∀ i, px i + w i ≤ W ∧ py i + h i ≤ H)
    (hcov : ∀ u v, u < W → v < H →
      ∃ i, (px i ≤ u ∧ u < px i + w i) ∧ (py i ≤ v ∧ v < py i + h i))
    (huniq : ∀ u v i j, (px i ≤ u ∧ u < px i + w i) ∧ (py i ≤ v ∧ v < py i + h i) →
      (px j ≤ u ∧ u < px j + w j) ∧ (py j ≤ v ∧ v < py j + h j) → i = j)
    (hS : ∀ i, TilesRect (w i) (h i) (S i)) (hd : ∀ i j x, x ∈ S i → x ∈ S j → i = j) :
    TilesRect W H (univ.biUnion S) := by
  classical
  obtain ⟨_, x, y, hb, ht⟩ := glue (κ := Unit) px py (fun _ => ()) hS hd
  have memT (a : ℕ) : a ∈ univ.biUnion S ↔ ∃ i, a ∈ S i := by simp
  refine ⟨x, y, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := (memT a).1 ha
    have h1 := hb i a hi
    have h2 := hin i
    omega
  · intro u v hu hv
    obtain ⟨i, ⟨hi1, hi2⟩, hi3, hi4⟩ := hcov u v hu hv
    obtain ⟨a, ⟨ha, hac⟩, hau⟩ := ht i u v hi1 hi2 hi3 hi4
    refine ⟨a, ⟨(memT a).2 ⟨_, ha⟩, hac⟩, ?_⟩
    rintro a' ⟨ha', hac'⟩
    obtain ⟨j, hj⟩ := (memT a').1 ha'
    have h1 := hb j a' hj
    have h2 := hac'
    unfold Covers at h2
    obtain rfl := huniq u v i j ⟨⟨hi1, hi2⟩, hi3, hi4⟩ ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    exact hau a' ⟨hj, hac'⟩

theorem grid {α β : Type} [Fintype α] [Fintype β] {U V : ℕ} {ox lx : α → ℕ} {oy ly : β → ℕ}
    (hx : Cut U ox lx) (hy : Cut V oy ly) {S : α × β → Finset ℕ}
    (hS : ∀ i, TilesRect (lx i.1) (ly i.2) (S i)) (hd : ∀ i j x, x ∈ S i → x ∈ S j → i = j) :
    TilesRect U V (univ.biUnion S) := by
  refine tile_regions (px := fun i => ox i.1) (py := fun i => oy i.2)
    (fun i => ⟨hx.1 i.1, hy.1 i.2⟩) (fun u v hu hv => ?_) (fun u v i j hi hj => ?_) hS hd
  · obtain ⟨i, hi⟩ := hx.2.1 u hu
    obtain ⟨j, hj⟩ := hy.2.1 v hv
    exact ⟨(i, j), hi, hj⟩
  · exact Prod.ext (hx.2.2 u i.1 j.1 hi.1.1 hi.1.2 hj.1.1 hj.1.2)
      (hy.2.2 v i.2 j.2 hi.2.1 hi.2.2 hj.2.1 hj.2.2)

theorem cut_one (U : ℕ) : Cut (ι := Unit) U (fun _ => 0) fun _ => U :=
  ⟨fun _ => by simp, fun t ht => ⟨(), by simp, by simpa using ht⟩, fun _ _ _ _ _ _ _ => rfl⟩

theorem cut_three (u : Fin 3 → ℕ) :
    Cut (u 0 + u 1 + u 2) ![0, u 0, u 0 + u 1] u := by
  refine ⟨fun i => ?_, fun t ht => ?_, fun t i j => ?_⟩
  · fin_cases i <;> simp
    omega
  · by_cases h0 : t < u 0
    · exact ⟨0, by simp, by simpa using h0⟩
    · by_cases h1 : t < u 0 + u 1
      · exact ⟨1, by simpa using h0, by simpa using h1⟩
      · exact ⟨2, by simpa using h1, by simpa using ht⟩
  · fin_cases i <;> fin_cases j <;> simp <;> omega

/-- The Chinese remainder theorem, with the solution in a given range. -/
lemma crt {a b : ℕ} (h : a.Coprime b) (ha : 0 < a) (hb : 0 < b) (B c : ℕ) :
    ∃ u, B ≤ u ∧ u < B + a * b ∧ u ≡ c [MOD a] ∧ b ∣ u := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h c 0
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have h1 : B ≤ a * b * B := Nat.le_mul_of_pos_left B hab
  have h2 : B + (k + (a * b * B - B)) % (a * b) ≡ k [MOD a * b] := by
    have e : B + (k + (a * b * B - B)) = k + a * b * B := by omega
    calc B + (k + (a * b * B - B)) % (a * b) ≡ B + (k + (a * b * B - B)) [MOD a * b] :=
          (Nat.mod_modEq _ _).add_left B
      _ = k + a * b * B := e
      _ ≡ k [MOD a * b] := by simp [Nat.ModEq]
  exact ⟨_, Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hab) B,
    (h2.of_mul_right b).trans hk1,
    (Nat.modEq_zero_iff_dvd).mp ((h2.of_mul_left a).trans hk2)⟩

theorem exists_cut {p : Fin 3 → ℕ} (hp : ∀ i, (p i).Prime) (hne : Function.Injective p) {U : ℕ}
    (hU : 2 * (p 0 * p 1 * p 2) ≤ U / 3) : ∃ u : Fin 3 → ℕ, u 0 + u 1 + u 2 = U ∧
      (∀ i r, r ≠ i → p r ∣ u i) ∧
      ∀ i, U / 3 ≤ u i + 2 * (p 0 * p 1 * p 2) ∧ u i ≤ U / 3 + p 0 * p 1 * p 2 + 2 := by
  have cop {i j : Fin 3} (h : i ≠ j) : (p i).Coprime (p j) :=
    (Nat.coprime_primes (hp i) (hp j)).mpr fun e => h (hne e)
  have c0 : (p 0).Coprime (p 1 * p 2) := (cop (by decide)).mul_right (cop (by decide))
  have c1 : (p 1).Coprime (p 0 * p 2) := (cop (by decide)).mul_right (cop (by decide))
  obtain ⟨a, a1, a2, a3, a4⟩ := crt c0 (hp 0).pos (Nat.mul_pos (hp 1).pos (hp 2).pos) (U / 3) U
  obtain ⟨b, b1, b2, b3, b4⟩ := crt c1 (hp 1).pos (Nat.mul_pos (hp 0).pos (hp 2).pos) (U / 3) U
  rw [← mul_assoc] at a2
  rw [← mul_assoc, mul_comm (p 1)] at b2
  have hab : a + b ≤ U := by omega
  have d0 : p 0 ∣ U - a - b :=
    Nat.dvd_sub ((Nat.modEq_iff_dvd' (by omega)).mp a3) ((dvd_mul_right _ _).trans b4)
  have d1 : p 1 ∣ U - a - b := by
    rw [Nat.sub_right_comm]
    exact Nat.dvd_sub ((Nat.modEq_iff_dvd' (by omega)).mp b3) ((dvd_mul_right _ _).trans a4)
  refine ⟨![a, b, U - a - b], ?_, ?_, ?_⟩
  · simp
    omega
  · intro i r hr
    fin_cases i <;> fin_cases r
    all_goals first
      | exact absurd rfl hr
      | exact (dvd_mul_right _ _).trans a4
      | exact (dvd_mul_left _ _).trans a4
      | exact (dvd_mul_right _ _).trans b4
      | exact (dvd_mul_left _ _).trans b4
      | exact d0
      | exact d1
  · intro i
    fin_cases i <;> simp <;> omega

/-- Regions `i` are filled one after another. If every region can be filled by at most `t` squares
that avoid the ones used before, then all can be filled by different squares. -/
theorem fill_all {ι : Type} [Fintype ι] {T : ι → Finset ℕ → Prop} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, ∀ Y : Finset ℕ, (#Y : ℝ) ≤ Fintype.card ι * t →
      ∃ S, T i S ∧ (#S : ℝ) ≤ t ∧ ∀ x ∈ S, x ∉ Y) :
    ∃ S : ι → Finset ℕ, (∀ i, T i (S i) ∧ (#(S i) : ℝ) ≤ t) ∧
      ∀ i j x, x ∈ S i → x ∈ S j → i = j := by
  classical
  have build (I : Finset ι) : ∃ S : ι → Finset ℕ, (∀ i ∈ I, T i (S i) ∧ (#(S i) : ℝ) ≤ t) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∀ x, x ∈ S i → x ∈ S j → i = j := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
    | @insert b I hb ih =>
      obtain ⟨S, hs, hsep⟩ := ih
      obtain ⟨B, hB, hBt, hBY⟩ := h b (I.biUnion S) <| by
        calc (#(I.biUnion S) : ℝ) ≤ ∑ i ∈ I, (#(S i) : ℝ) := by exact_mod_cast card_biUnion_le
          _ ≤ ∑ _i ∈ I, t := sum_le_sum fun i hi => (hs i hi).2
          _ = #I * t := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ I) ht
      have old (i : ι) (hi : i ∈ I) : Function.update S b B i = S i :=
        Function.update_of_ne (fun e : i = b => hb (e ▸ hi)) B S
      have new : Function.update S b B b = B := Function.update_self ..
      have sep (i : ι) (hi : i ∈ I) (x : ℕ) (hx : x ∈ S i) (hx' : x ∈ B) : False :=
        hBY x hx' (mem_biUnion.mpr ⟨i, hi, hx⟩)
      refine ⟨Function.update S b B, fun i hi => ?_, fun i hi j hj x hx hy => ?_⟩
      · rcases mem_insert.mp hi with rfl | hi
        · rw [new]
          exact ⟨hB, hBt⟩
        · rw [old i hi]
          exact hs i hi
      · rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
        · rfl
        · rw [new] at hx
          rw [old j hj'] at hy
          exact (sep j hj' x hy hx).elim
        · rw [new] at hy
          rw [old i hi'] at hx
          exact (sep i hi' x hx hy).elim
        · rw [old i hi'] at hx
          rw [old j hj'] at hy
          exact hsep i hi' j hj' x hx hy
  obtain ⟨S, h1, h2⟩ := build univ
  exact ⟨S, fun i => h1 i (mem_univ i), fun i j x => h2 i (mem_univ i) j (mem_univ j) x⟩

end StrongFilling
