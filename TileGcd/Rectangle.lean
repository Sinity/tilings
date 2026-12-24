module

public import TileGcd.Nonmultiples
import Mathlib

@[expose] public section

/-!
# Large primes in rectangles

If a prime `p` divides the side of some tile of a rectangle, but neither side of the rectangle,
then `p < C ^ 2`, where `C` is the middle binomial coefficient of the number of nonmultiples
(`prime_lt_sq`).

Take the graph of the nonmultiples between the heights modulo `p`, as in `Nonmultiples`, but
without the board edge. Its reduced Laplace matrix `L = Bᵀ * B` is positive definite. Let `c` be the
row of the board, `τ = det L`, `u = adj L * c` and `σ = c ⬝ u`. The sides `s` satisfy
`Bᵀ * s = W * c`.

* Modulo `p` the heights `T` satisfy `B * T = s` and `c ⬝ T = H`. So `τ * H = W * σ`.
* Over the integers `|B * u| ^ 2 = τ * σ` and `s ⬝ (B * u) = W * σ`. By Cauchy and Schwarz
  `W ^ 2 * σ ≤ |s| ^ 2 * τ < W * H * τ`.

The other axis gives `τ'` and `σ'`. So `p` divides `τ * τ' - σ * σ'`, which is positive.
-/

namespace TileGcd.Repeated
open Finset Matrix

section matrix
variable {ι N : Type*} [Fintype ι] [Fintype N] [DecidableEq N]

/-- The two relations between `τ = det (Bᵀ * B)` and `σ = c ⬝ adj (Bᵀ * B) * c`. -/
theorem laplace_ratio {R : Type*} [CommRing R] (B : Matrix ι N ℤ) (c : N → ℤ) (s : ι → ℤ) (w : ℤ)
    (T : N → R) (hs : Bᵀ *ᵥ s = w • c) (hT : B.map (Int.castRingHom R) *ᵥ T = fun i => (s i : R))
    (hB : ∀ f : N → ℝ, B.map (Int.castRingHom ℝ) *ᵥ f = 0 → f = 0) :
    ∃ σ : ℤ, 0 ≤ σ ∧ 0 < (Bᵀ * B).det ∧
      ((Bᵀ * B).det : R) * ((fun x => (c x : R)) ⬝ᵥ T) = w * σ ∧
      w ^ 2 * σ ≤ (∑ i, s i ^ 2) * (Bᵀ * B).det := by
  set L := Bᵀ * B with hL
  set u := L.adjugate *ᵥ c with hu
  have pos : 0 < L.det := by
    have h1 : ((B.map (Int.castRingHom ℝ))ᴴ * B.map (Int.castRingHom ℝ)).PosDef := by
      refine PosDef.conjTranspose_mul_self _ ?_
      refine (injective_iff_map_eq_zero (B.map (Int.castRingHom ℝ)).mulVecLin).mpr hB
    have h2 : (B.map (Int.castRingHom ℝ))ᴴ * B.map (Int.castRingHom ℝ) =
        (Int.castRingHom ℝ).mapMatrix L := by
      rw [hL, RingHom.mapMatrix_apply, Matrix.map_mul, conjTranspose_eq_transpose_of_trivial]
      rfl
    have h3 := h1.det_pos
    rw [h2, ← RingHom.map_det, eq_intCast] at h3
    exact Int.cast_pos.mp h3
  have hLu : L *ᵥ u = L.det • c := by
    rw [hu, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have e1 : (B *ᵥ u) ⬝ᵥ (B *ᵥ u) = L.det * (c ⬝ᵥ u) := by
    rw [dotProduct_mulVec, vecMul_mulVec, ← hL, ← dotProduct_mulVec, hLu, dotProduct_smul,
      dotProduct_comm, smul_eq_mul]
  have e2 : s ⬝ᵥ (B *ᵥ u) = w * (c ⬝ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, smul_dotProduct, smul_eq_mul]
  have nonneg : 0 ≤ c ⬝ᵥ u := by
    refine nonneg_of_mul_nonneg_right ?_ pos
    rw [← e1]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨c ⬝ᵥ u, nonneg, pos, ?_, ?_⟩
  · set φ := Int.castRingHom R
    have k1 : (L.map φ) *ᵥ T = fun x => (w : R) * c x := by
      have h1 : L.map φ = (B.map φ)ᵀ * B.map φ := by
        rw [hL, Matrix.map_mul, transpose_map]
      rw [h1, ← mulVec_mulVec, hT]
      funext x
      have h2 := congrArg (Int.cast : ℤ → R) (congrFun hs x)
      simpa [mulVec, dotProduct, φ] using h2
    have k2 : (fun x => ((L.det : ℤ) : R) * c x) = (fun x => (u x : R)) ᵥ* L.map φ := by
      have h1 : Lᵀ = L := by rw [hL, transpose_mul, transpose_transpose]
      rw [← mulVec_transpose, show (L.map φ)ᵀ = L.map φ from congrArg (·.map φ) h1]
      funext x
      have h2 := congrArg (Int.cast : ℤ → R) (congrFun hLu x)
      simpa [mulVec, dotProduct, φ] using h2.symm
    have k3 : ((L.det : ℤ) : R) * ((fun x => (c x : R)) ⬝ᵥ T) =
        (fun x => ((L.det : ℤ) : R) * c x) ⬝ᵥ T := by
      simp only [dotProduct, mul_sum, mul_assoc]
    rw [k3, k2, ← dotProduct_mulVec, k1]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  · rcases nonneg.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact mul_nonneg (sum_nonneg fun i _ => sq_nonneg _) pos.le
    · have h1 := sum_mul_sq_le_sq_mul_sq univ s (B *ᵥ u)
      have h2 : ∑ i, (B *ᵥ u) i ^ 2 = L.det * (c ⬝ᵥ u) := by
        rw [← e1]
        exact sum_congr rfl fun i _ => sq _
      rw [show ∑ i, s i * (B *ᵥ u) i = w * (c ⬝ᵥ u) from e2, h2] at h1
      refine le_of_mul_le_mul_right ?_ h0
      linarith

end matrix

section graph
variable {V ι : Type*} {R : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  [CommRing R]

/-- Edges `a i — b i` carry a flow `s` of strength `w` from `a₀` to `b₀`, which is also the
difference of a potential `t` in the ring `R`. -/
theorem graph_ratio (a b : ι → V) (a₀ b₀ : V) (s : ι → ℤ) {w : ℤ} (hw : w ≠ 0) (t : V → R)
    (flow : ∀ φ : V → ℤ, ∑ i, s i * (φ (b i) - φ (a i)) = w * (φ b₀ - φ a₀))
    (pot : ∀ i, t (b i) - t (a i) = s i) :
    ∃ τ σ : ℤ, 0 < τ ∧ 0 ≤ σ ∧ τ ≤ (Fintype.card ι).choose (Fintype.card ι / 2) ∧
      (τ : R) * (t b₀ - t a₀) = w * σ ∧ w ^ 2 * σ ≤ (∑ i, s i ^ 2) * τ := by
  classical
  -- every component has a root, where the potential is set to zero
  let q : Setoid V := Relation.EqvGen.setoid fun u v => ∃ i, u = a i ∧ v = b i
  let root (v : V) : V := (Quotient.mk q v).out
  have hedge (i : ι) : root (a i) = root (b i) :=
    congrArg Quotient.out (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩))
  have hidem (v : V) : root (root v) = root v :=
    congrArg Quotient.out (Quotient.out_eq (Quotient.mk q v))
  have hconst {X : Type} (F : V → X) (hF : ∀ i, F (a i) = F (b i)) (v : V) : F (root v) = F v := by
    have gen (u v : V) (h : Relation.EqvGen (fun u v => ∃ i, u = a i ∧ v = b i) u v) :
        F u = F v := by
      induction h with
      | rel _ _ h => obtain ⟨i, rfl, rfl⟩ := h; exact hF i
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
    exact gen _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk q v)))
  have hroot : root a₀ = root b₀ := by
    have h := flow fun v => if root v = root b₀ then 1 else 0
    simp only [hedge, sub_self, mul_zero, sum_const_zero, ite_true] at h
    by_contra hne
    rw [ite_eq_right hne, sub_zero, mul_one] at h
    exact hw h.symm
  let N := {v : V // root v ≠ v}
  let row (u v : V) (x : N) : ℤ := (if v = x.1 then 1 else 0) - (if u = x.1 then 1 else 0)
  have hdiff (u v : V) : IsDiff (row u v) := by
    have key (c : V) : ∃ c' : Option N, ∀ x : N, (c = x.1 ↔ c' = some x) := by
      by_cases hc : root c ≠ c
      · exact ⟨some ⟨c, hc⟩, fun x => by rw [Option.some_inj, Subtype.ext_iff]⟩
      · refine ⟨none, fun x => ⟨?_, fun h => by simp at h⟩⟩
        rintro rfl
        exact absurd x.2 hc
    obtain ⟨v', hv⟩ := key v
    obtain ⟨u', hu⟩ := key u
    exact ⟨v', u', fun x => by simp only [row, hv, hu]⟩
  have pair {A : Type} [CommRing A] (F : V → A) (hF : ∀ v, root v = v → F v = 0) (u v : V) :
      ∑ x : N, ((row u v x : ℤ) : A) * F x.1 = F v - F u := by
    have one (c : V) : ∑ x : N, (if c = x.1 then F x.1 else 0) = F c := by
      by_cases hc : root c ≠ c
      · rw [sum_eq_single (⟨c, hc⟩ : N)]
        · simp
        · intro x _ hx
          refine ite_eq_right ?_
          rintro rfl
          exact hx rfl
        · simp
      · rw [hF c (not_not.mp hc)]
        refine sum_eq_zero fun x _ => ite_eq_right ?_
        rintro rfl
        exact hc x.2
    rw [← one v, ← one u, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [row]
    split_ifs <;> simp
  let B : Matrix ι N ℤ := fun i => row (a i) (b i)
  let T (v : V) : R := t v - t (root v)
  have T0 (v : V) (h : root v = v) : T v = 0 := by simp only [T, h, sub_self]
  obtain ⟨σ, h1, h2, h3, h4⟩ := laplace_ratio B (row a₀ b₀) s w (fun x : N => T x.1)
    (by
      funext x
      have h := flow fun v => if v = x.1 then 1 else 0
      simp only [mulVec, dotProduct, B, row, Pi.smul_apply, smul_eq_mul]
      rw [← h]
      exact sum_congr rfl fun i _ => mul_comm _ _)
    (by
      funext i
      refine (pair T T0 (a i) (b i)).trans ?_
      simp only [T, hedge i, ← pot i]
      ring)
    (by
      intro f hf
      let F (v : V) : ℝ := if h : root v ≠ v then f ⟨v, h⟩ else 0
      have F0 (v : V) (h : root v = v) : F v = 0 := dite_eq_right (not_not.mpr h)
      have Fx (x : N) : F x.1 = f x := dite_eq_left x.2
      have hF (i : ι) : F (a i) = F (b i) := by
        have h := pair F F0 (a i) (b i)
        simp only [Fx] at h
        have h' : ∑ x : N, ((row (a i) (b i) x : ℤ) : ℝ) * f x = 0 := congrFun hf i
        rw [h'] at h
        linarith
      funext x
      rw [← Fx, ← hconst F hF x.1, F0 _ (hidem _)]
      rfl)
  refine ⟨_, σ, h2, h1, (det_gram_le B fun i => hdiff _ _).trans ?_, ?_, h4⟩
  · exact_mod_cast Nat.choose_le_middle _ _
  · rw [← h3]
    congr 1
    refine Eq.trans ?_ (pair T T0 a₀ b₀).symm
    simp only [T, hroot]
    ring

end graph

variable {ι : Type*} [Fintype ι] {W H : ℕ} {s x y : ι → ℕ}

/-- The relations of the header for the heights of a tiling. -/
theorem SquareTiling.ratio (h : SquareTiling W H s x y) {m : ℕ} (hm : 0 < m)
    (hi : ∃ i, m ∣ s i) : ∃ τ σ : ℤ, 0 < τ ∧ 0 ≤ σ ∧
      τ ≤ (nonmult m s).choose (nonmult m s / 2) ∧
      (m : ℤ) ∣ τ * H - W * σ ∧ W * σ < H * τ := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let K := {i : ι // ¬ m ∣ s i}
  have zero (i : ι) (hi : m ∣ s i) : ((s i : ℕ) : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hi
  have split (g : ι → ℤ) (hg : ∀ i, m ∣ s i → g i = 0) : ∑ i : K, g i.1 = ∑ i, g i := by
    rw [← sum_subtype (univ.filter fun i => ¬ m ∣ s i) (by simp) g, sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs with hi <;> simp [hg i, hi]
  have hW : (0 : ℤ) < W := by exact_mod_cast h.posW
  obtain ⟨τ, σ, h1, h2, h3, h4, h5⟩ := graph_ratio (R := ZMod m)
    (fun i : K => ((y i.1 : ℕ) : ZMod m)) (fun i : K => ((y i.1 + s i.1 : ℕ) : ZMod m))
    ((0 : ℕ) : ZMod m) ((H : ℕ) : ZMod m) (fun i => ((s i.1 : ℕ) : ℤ)) hW.ne' id
    (fun φ => by
      rw [← h.potential fun v => φ (v : ZMod m)]
      refine split (fun i => ((s i : ℕ) : ℤ) *
        (φ ((y i + s i : ℕ) : ZMod m) - φ ((y i : ℕ) : ZMod m))) fun i hi => ?_
      simp [Nat.cast_add, zero i hi])
    (fun i => by simp)
  rw [show Fintype.card K = nonmult m s from Fintype.card_subtype _] at h3
  refine ⟨τ, σ, h1, h2, h3, ?_, ?_⟩
  · refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast
    simpa [sub_eq_zero] using h4
  · have energy : ∑ i : K, ((s i.1 : ℕ) : ℤ) ^ 2 < W * H := by
      obtain ⟨j, hj⟩ := hi
      have e3 : ∑ i, ((s i : ℕ) : ℤ) ^ 2 = (W : ℤ) * H := by exact_mod_cast h.area
      rw [← e3, ← sum_subtype (univ.filter fun i => ¬ m ∣ s i) (by simp)
        fun i => ((s i : ℕ) : ℤ) ^ 2]
      refine sum_lt_sum_of_subset (filter_subset _ _) (mem_univ j) (by simp [hj]) ?_
        fun i _ _ => sq_nonneg _
      have := (h.fits j).1
      positivity
    have h6 := h5.trans_lt (mul_lt_mul_of_pos_right energy h1)
    refine lt_of_mul_lt_mul_left ?_ hW.le
    linarith

/-- **A prime that divides the side of some tile, but neither side of the rectangle**, is less
than the square of a binomial coefficient. -/
theorem prime_lt_sq (h : SquareTiling W H s x y) {p : ℕ} (pp : p.Prime) (hi : ∃ i, p ∣ s i)
    (hW : ¬ p ∣ W) (hH : ¬ p ∣ H) :
    p < (nonmult p s).choose (nonmult p s / 2) ^ 2 := by
  obtain ⟨τ, σ, a1, a2, a3, a4, a5⟩ := h.ratio pp.pos hi
  obtain ⟨τ', σ', b1, b2, b3, b4, b5⟩ := h.swap.ratio pp.pos hi
  set C := (nonmult p s).choose (nonmult p s / 2)
  have pz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp pp
  have nW : ¬ (p : ℤ) ∣ W := fun h => hW (Int.natCast_dvd_natCast.mp h)
  have nH : ¬ (p : ℤ) ∣ H := fun h => hH (Int.natCast_dvd_natCast.mp h)
  have hW0 : (0 : ℤ) < W := by exact_mod_cast h.posW
  have hH0 : (0 : ℤ) < H := by exact_mod_cast h.posH
  have hC : τ * τ' ≤ (C : ℤ) ^ 2 := by nlinarith
  -- `σ` cannot vanish unless `p` divides `τ`
  have small {t : ℤ} (h0 : 0 < t) (h1 : t ≤ C) (h2 : (p : ℤ) ∣ t) : p < C ^ 2 := by
    have h3 : p ≤ C := by exact_mod_cast (Int.le_of_dvd h0 h2).trans h1
    have := pp.one_lt
    nlinarith
  rcases a2.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, sub_zero] at a4
    exact small a1 a3 ((pz.dvd_or_dvd a4).resolve_right nH)
  rcases b2.eq_or_lt with h0' | h0'
  · rw [← h0', mul_zero, sub_zero] at b4
    exact small b1 b3 ((pz.dvd_or_dvd b4).resolve_right nW)
  have hd : (p : ℤ) ∣ τ * τ' - σ * σ' := by
    have h1 : (p : ℤ) ∣ W * (H * (τ * τ' - σ * σ')) := by
      have := (a4.mul_right (τ' * W)).add (b4.mul_right (W * σ))
      convert this using 1
      ring
    exact ((pz.dvd_or_dvd h1).resolve_left nW |> pz.dvd_or_dvd).resolve_left nH
  have hpos : 0 < τ * τ' - σ * σ' := by
    have h1 : (W * σ) * (H * σ') < (H * τ) * (W * τ') :=
      mul_lt_mul'' a5 b5 (by positivity) (by positivity)
    have h2 : 0 < (W * H : ℤ) * (τ * τ' - σ * σ') := by linarith
    exact pos_of_mul_pos_right h2 (by positivity)
  have h1 := Int.le_of_dvd hpos hd
  have h2 : 0 < σ * σ' := mul_pos h0 h0'
  have h3 : (p : ℤ) < (C : ℤ) ^ 2 := by linarith
  exact_mod_cast h3

/-- The same bound as a power of four. -/
theorem prime_lt_four_pow (h : SquareTiling W H s x y) {p : ℕ} (pp : p.Prime)
    (hi : ∃ i, p ∣ s i) (hW : ¬ p ∣ W) (hH : ¬ p ∣ H) : p < 4 ^ nonmult p s := by
  refine (prime_lt_sq h pp hi hW hH).trans_le ?_
  calc _ ≤ (2 ^ nonmult p s) ^ 2 := Nat.pow_le_pow_left (Nat.choose_le_two_pow _ _) 2
    _ = 4 ^ nonmult p s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

end TileGcd.Repeated
