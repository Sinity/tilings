module

public import SquareTilings.Avoiding
import Mathlib.Tactic

/-!
# Gluing cells, cutting lengths, and the room for new sides

`glue` puts tiled rectangles next to each other. `axis` cuts a length into pieces
between `N` and `2N`, and `grid_tiles` combines both for a square. `budget` turns
`a^25 ≤ N^24` into the condition of the filling lemma.
-/

@[expose] public section

namespace SquareTilings
open Finset

/-- Place tiled cells at `(px i, py i)` on boards `b i`. -/
theorem glue {κ ι : Type} [Nonempty κ] {S : ι → Finset ℕ} {w h : ι → ℕ}
    (px py : ι → ℕ) (b : ι → κ)
    (hS : ∀ i, TilesRect (w i) (h i) (S i)) (hd : ∀ i j x, x ∈ S i → x ∈ S j → i = j) :
    ∃ (k : ℕ → κ) (x y : ℕ → ℕ),
      (∀ i, ∀ n ∈ S i, 1 ≤ n ∧ k n = b i ∧ px i ≤ x n ∧ x n + n ≤ px i + w i ∧
        py i ≤ y n ∧ y n + n ≤ py i + h i) ∧
      ∀ i u v, px i ≤ u → u < px i + w i → py i ≤ v → v < py i + h i →
        ∃! n, n ∈ S i ∧ Covers (x n) (y n) n u v := by
  classical
  choose X Y hb hc using hS
  rcases isEmpty_or_nonempty ι with he | hne
  · exact ⟨fun _ => Classical.arbitrary κ, fun _ => 0, fun _ => 0, fun i => he.elim i,
      fun i => he.elim i⟩
  let f (n : ℕ) : ι := if hn : ∃ i, n ∈ S i then hn.choose else Classical.arbitrary ι
  have hf (i : ι) (n : ℕ) (hn : n ∈ S i) : f n = i := by
    have he : ∃ i, n ∈ S i := ⟨i, hn⟩
    simp only [f, he, dite_true]
    exact hd _ _ n he.choose_spec hn
  refine ⟨fun n => b (f n), fun n => px (f n) + X (f n) n, fun n => py (f n) + Y (f n) n, ?_, ?_⟩
  · intro i n hn
    have := hb i n hn
    simp only [hf i n hn]
    exact ⟨this.1, trivial, by omega, by omega, by omega, by omega⟩
  · intro i u v h1 h2 h3 h4
    obtain ⟨n, ⟨hn, hcov⟩, huniq⟩ := hc i (u - px i) (v - py i) (by omega) (by omega)
    refine ⟨n, ⟨hn, ?_⟩, ?_⟩
    · simp only [hf i n hn]
      unfold Covers at hcov ⊢
      omega
    · rintro n' ⟨hn', hcov'⟩
      refine huniq n' ⟨hn', ?_⟩
      simp only [hf i n' hn'] at hcov'
      unfold Covers at hcov' ⊢
      omega

/-- Cut a length `V` into `V / N` pieces between `N` and `2N`. -/
theorem axis {N V : ℕ} (hN : 0 < N) :
    ∃ off len : Fin (V / N) → ℕ,
      (∀ i, N ≤ len i ∧ len i ≤ 2 * N ∧ off i + len i ≤ V) ∧
      (N ≤ V → ∀ t < V, ∃ i, off i ≤ t ∧ t < off i + len i) ∧
      ∀ t i j, off i ≤ t → t < off i + len i → off j ≤ t → t < off j + len j → i = j := by
  have hdiv := Nat.div_add_mod V N
  have hmod := Nat.mod_lt V hN
  refine ⟨fun i => i.val * N, fun i => if i.val + 1 = V / N then N + V % N else N, ?_, ?_, ?_⟩
  · intro i
    have h1 : (i.val + 1) * N ≤ V / N * N := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.mul_comm (V / N), Nat.add_mul] at h1
    dsimp only
    split
    · omega
    · omega
  · intro hV t ht
    have ha : 0 < V / N := Nat.div_pos hV hN
    have h2 := Nat.div_add_mod t N
    have h3 := Nat.mod_lt t hN
    by_cases h : t / N + 1 < V / N
    · refine ⟨⟨t / N, by omega⟩, ?_⟩
      dsimp only
      rw [ite_eq_right (by omega), Nat.mul_comm]
      omega
    · refine ⟨⟨V / N - 1, by omega⟩, ?_⟩
      dsimp only
      rw [ite_eq_left (by omega)]
      have h4 : (V / N - 1) * N + N = N * (V / N) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha, Nat.mul_comm]
      have h5 : N * (V / N - 1) ≤ N * (t / N) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_comm N (V / N - 1)] at h5
      omega
  · have key : ∀ t (i j : Fin (V / N)), i.val < j.val →
        t < i.val * N + (if i.val + 1 = V / N then N + V % N else N) → j.val * N ≤ t → False := by
      intro t i j hij h1 h2
      rw [ite_eq_right (by have := j.isLt; omega)] at h1
      have h3 : (i.val + 1) * N ≤ j.val * N := Nat.mul_le_mul_right _ hij
      rw [Nat.add_mul] at h3
      omega
    intro t i j h1 h2 h3 h4
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (key t i j h h2 h3).elim
    · exact Fin.ext h
    · exact (key t j i h h4 h1).elim

/-- Tiled cells of a square grid tile the big square. -/
theorem grid_tiles {N L : ℕ} (hNL : N ≤ L) {off len : Fin (L / N) → ℕ}
    (hlen : ∀ i, N ≤ len i ∧ len i ≤ 2 * N ∧ off i + len i ≤ L)
    (hcov : N ≤ L → ∀ t < L, ∃ i, off i ≤ t ∧ t < off i + len i)
    (huniq : ∀ t i j, off i ≤ t → t < off i + len i → off j ≤ t → t < off j + len j → i = j)
    {S : Fin (L / N) × Fin (L / N) → Finset ℕ}
    (hS : ∀ i, TilesRect (len i.1) (len i.2) (S i))
    (hd : ∀ i j x, x ∈ S i → x ∈ S j → i = j) : TilesRect L L (univ.biUnion S) := by
  classical
  obtain ⟨_, x, y, hb, ht⟩ := glue (κ := Unit) (fun i => off i.1) (fun i => off i.2)
    (fun _ => ()) hS hd
  have memT (a : ℕ) : a ∈ univ.biUnion S ↔ ∃ i, a ∈ S i := by simp
  refine ⟨x, y, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := (memT a).1 ha
    have h1 := hb i a hi
    have h2 := hlen i.1
    have h3 := hlen i.2
    omega
  · intro u v hu hv
    obtain ⟨i, hi1, hi2⟩ := hcov hNL u hu
    obtain ⟨j, hj1, hj2⟩ := hcov hNL v hv
    obtain ⟨a, ⟨ha, hac⟩, hau⟩ := ht (i, j) u v hi1 hi2 hj1 hj2
    refine ⟨a, ⟨(memT a).2 ⟨_, ha⟩, hac⟩, ?_⟩
    rintro a' ⟨ha', hac'⟩
    obtain ⟨⟨i', j'⟩, hi'⟩ := (memT a').1 ha'
    have h1 := hb _ a' hi'
    have h2 := hac'
    unfold Covers at h2
    dsimp only at h1
    obtain rfl := huniq u i i' hi1 hi2 (by omega) (by omega)
    obtain rfl := huniq v j j' hj1 hj2 (by omega) (by omega)
    exact hau a' ⟨hi', hac'⟩

/-- Give each element of `F` its own index; `0` marks an index left free. -/
theorem assign {ι : Type} [Fintype ι] (F : Finset ℕ) (h : F.card ≤ Fintype.card ι) :
    ∃ c : ι → ℕ, (∀ i, c i = 0 ∨ c i ∈ F) ∧ (∀ x ∈ F, ∃ i, c i = x) ∧
      ∀ i j, c i = c j → c i ≠ 0 → i = j := by
  classical
  obtain ⟨e⟩ : Nonempty (↥F ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  let c (i : ι) : ℕ := if hi : ∃ x : ↥F, e x = i then hi.choose.val else 0
  have hc (x : ↥F) : c (e x) = x.val := by
    have hi : ∃ y : ↥F, e y = e x := ⟨x, rfl⟩
    simp only [c, hi, dite_true]
    exact congrArg Subtype.val (e.injective hi.choose_spec)
  have hc' (i : ι) (h0 : c i ≠ 0) : ∃ x : ↥F, e x = i := by
    by_contra hn
    exact h0 (by simp only [c, hn, dite_false])
  refine ⟨c, ?_, fun x hx => ⟨e ⟨x, hx⟩, hc ⟨x, hx⟩⟩, ?_⟩
  · intro i
    by_cases h0 : c i = 0
    · exact Or.inl h0
    · obtain ⟨x, rfl⟩ := hc' i h0
      exact Or.inr (hc x ▸ x.property)
  · intro i j hij h0
    obtain ⟨x, rfl⟩ := hc' i h0
    obtain ⟨y, rfl⟩ := hc' j (hij ▸ h0)
    rw [hc, hc] at hij
    rw [Subtype.ext hij]

/-- If `a^25 ≤ N^24` then `a N^(1/100) ≤ N^(97/100)`. -/
theorem budget {a N : ℕ} (hN : 1 ≤ N) (h : a ^ 25 ≤ N ^ 24) :
    (a : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ ((97 : ℝ) / 100) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN1 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : (a : ℝ) ≤ (N : ℝ) ^ ((24 : ℝ) / 25) := by
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg a) (by positivity)
      (by norm_num : 25 ≠ 0)).1 ?_
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((24 : ℝ) / 25)), ← Real.rpow_mul hN0,
      show (24 : ℝ) / 25 * ((25 : ℕ) : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast h
  calc
    _ ≤ (N : ℝ) ^ ((24 : ℝ) / 25) * (N : ℝ) ^ ((1 : ℝ) / 100) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by rw [← Real.rpow_add hN1]; norm_num

/-- The factor `N^(1/100)` is at least `1`. -/
theorem one_le_root {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

set_option exponentiation.threshold 1000 in
/-- New squares are larger than everything within the budget. -/
theorem new_side_large {a N x : ℕ} (hN : 1 ≤ N) (h : a ^ 25 ≤ N ^ 24)
    (hx : N ^ 995 ≤ x ^ 1000) : a ≤ x := by
  refine (Nat.pow_le_pow_iff_left (by norm_num : 1000 ≠ 0)).1 ?_
  calc
    a ^ 1000 = (a ^ 25) ^ 40 := by rw [← pow_mul]
    _ ≤ (N ^ 24) ^ 40 := Nat.pow_le_pow_left h _
    _ = N ^ (24 * 40) := (pow_mul N 24 40).symm
    _ ≤ N ^ 995 := Nat.pow_le_pow_right hN (by norm_num)
    _ ≤ _ := hx

end SquareTilings
