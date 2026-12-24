module

public import TilePrimes.Rigidity
public import TilePrimes.Determinant
import Mathlib.Tactic

@[expose] public section

/-!
# Large primes

A rectangle is tiled by integer squares, and equal squares are allowed. Let `m` divide a side of
the rectangle or the side of a tile, let `k` be the number of tiles whose side is not a multiple
of `m`, and let `g` be the gcd of the sides. Then `m` divides `D * g` for some
`0 < D ≤ choose k (k / 2)` (`modulus_bound_rect`). This removes the hypothesis `W ≡ H` of
`modulus_bound`.

The proof takes one equation for each nonmultiple and one unknown for each nonzero residue class
of a line. By rigidity the only real solution is zero, so some square submatrix has a determinant
`D ≠ 0`. Modulo `m` the residues themselves are a solution, so `D` times each residue is zero.
-/

namespace TileGcd.Repeated
open Finset Matrix

section difference
variable {α : Type*} [DecidableEq α]

/-- The row `e_v - e_u` on the elements of `C`; a unit vector outside `C` is left out. -/
def diffRow (C : Finset α) (u v : α) (c : C) : ℤ :=
  (if v = c.1 then 1 else 0) - (if u = c.1 then 1 else 0)

lemma isDiff_diffRow (C : Finset α) (u v : α) : IsDiff (diffRow C u v) := by
  have key (a : α) : ∃ a' : Option C, ∀ c : C, (a = c.1 ↔ a' = some c) := by
    by_cases ha : a ∈ C
    · exact ⟨some ⟨a, ha⟩, fun c => by rw [Option.some_inj, Subtype.ext_iff]⟩
    · exact ⟨none, fun c => ⟨fun e => absurd (e ▸ c.2) ha, fun e => by simp at e⟩⟩
  obtain ⟨v', hv⟩ := key v
  obtain ⟨u', hu⟩ := key u
  exact ⟨v', u', fun c => by simp only [diffRow, hv, hu]⟩

lemma sum_diffRow {A : Type*} [CommRing A] {C : Finset α} {u v : α} {F : α → A}
    (hu : u ∉ C → F u = 0) (hv : v ∉ C → F v = 0) :
    ∑ c : C, (diffRow C u v c : A) * F c.1 = F v - F u := by
  have one {a : α} (ha : a ∉ C → F a = 0) :
      ∑ c : C, (if a = c.1 then F c.1 else 0) = F a := by
    rw [sum_coe_sort C fun c => if a = c then F c else 0, sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (ha h).symm
  rw [← one hu, ← one hv, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [diffRow]
  split_ifs <;> simp

end difference

variable {ι : Type*} [Fintype ι] {W H : ℕ} {s x y : ι → ℕ}

/-- An integer tiling, with its coordinates read as real numbers. -/
theorem SquareTiling.packed (h : SquareTiling W H s x y) :
    Packed univ (fun i => (s i : ℝ)) (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) W H where
  fits i _ := by
    have := h.fits i
    exact ⟨⟨by positivity, by exact_mod_cast this.2.1⟩, by positivity, by exact_mod_cast this.2.2⟩
  apart i _ j _ ne := by exact_mod_cast h.apart i j ne

/-- The nonzero residue classes modulo `m` of the lines on one axis. -/
def residues (m W : ℕ) (s x : ι → ℕ) : Finset (ZMod m) :=
  (insert (W : ZMod m) (univ.image (fun i => (x i : ZMod m)) ∪
    univ.image fun i => ((x i + s i : ℕ) : ZMod m))).erase 0

lemma exists_line {m : ℕ} {c : ZMod m} (hc : c ∈ residues m W s x) :
    ∃ u : ℕ, (u : ZMod m) = c ∧
      (u : ℝ) ∈ lines univ (fun i => (s i : ℝ)) (fun i => (x i : ℝ)) W := by
  simp only [residues, mem_erase, mem_insert, mem_union, mem_image, mem_univ, true_and] at hc
  obtain ⟨-, rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := hc
  · exact ⟨W, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨x i, rfl, Or.inr (Or.inr ⟨i, mem_univ i, Or.inl rfl⟩)⟩
  · exact ⟨x i + s i, rfl, Or.inr (Or.inr ⟨i, mem_univ i, Or.inr (Nat.cast_add _ _)⟩)⟩

lemma left_eq_zero {m : ℕ} {i : ι} (h : (x i : ZMod m) ∉ residues m W s x) :
    (x i : ZMod m) = 0 := by
  by_contra h0
  exact h (by simp [residues, h0])

lemma right_eq_zero {m : ℕ} {i : ι} (h : ((x i + s i : ℕ) : ZMod m) ∉ residues m W s x) :
    ((x i + s i : ℕ) : ZMod m) = 0 := by
  by_contra h0
  exact h (mem_erase.mpr ⟨h0, mem_insert_of_mem (mem_union_right _
    (mem_image_of_mem _ (mem_univ i)))⟩)

/-- The equations of the nonmultiples of `m`: for each of them, the increment along the
horizontal side minus the increment along the vertical side, as a function of residues. -/
def equations (m W H : ℕ) (s x y : ι → ℕ) :
    Matrix {i // ¬ m ∣ s i} (residues m W s x ⊕ residues m H s y) ℤ := fun i =>
  Sum.elim (diffRow _ (x i.1 : ZMod m) ((x i.1 + s i.1 : ℕ) : ZMod m))
    (diffRow _ ((y i.1 + s i.1 : ℕ) : ZMod m) (y i.1 : ZMod m))

/-- Functions of the residues, zero at the class of `0`, that solve the equations of the
nonmultiples are zero on all lines. -/
theorem equations_injective (h : SquareTiling W H s x y) {m : ℕ}
    (hyp : m ∣ W ∨ m ∣ H ∨ ∃ i, m ∣ s i) (w : residues m W s x ⊕ residues m H s y → ℝ)
    (hw : (equations m W H s x y).map (Int.castRingHom ℝ) *ᵥ w = 0) : w = 0 := by
  let F (c : ZMod m) : ℝ := if hc : c ∈ residues m W s x then w (.inl ⟨c, hc⟩) else 0
  let G (c : ZMod m) : ℝ := if hc : c ∈ residues m H s y then w (.inr ⟨c, hc⟩) else 0
  have F0 {c : ZMod m} (hc : c ∉ residues m W s x) : F c = 0 := dite_eq_right hc
  have G0 {c : ZMod m} (hc : c ∉ residues m H s y) : G c = 0 := dite_eq_right hc
  have Fw (c : residues m W s x) : F c.1 = w (.inl c) := dite_eq_left c.2
  have Gw (c : residues m H s y) : G c.1 = w (.inr c) := dite_eq_left c.2
  have Fz : F 0 = 0 := F0 (notMem_erase _ _)
  have Gz : G 0 = 0 := G0 (notMem_erase _ _)
  have zero {n : ℕ} (hn : m ∣ n) : (n : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  have sq (i : ι) : F ((x i + s i : ℕ) : ZMod m) - F (x i : ZMod m) =
      G ((y i + s i : ℕ) : ZMod m) - G (y i : ZMod m) := by
    by_cases hi : m ∣ s i
    · simp [Nat.cast_add, zero hi]
    · have e := congrFun hw ⟨i, hi⟩
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, equations, map_apply, Sum.elim_inl,
        Sum.elim_inr, ← Fw, ← Gw, eq_intCast, Pi.zero_apply] at e
      rw [sum_diffRow F0 F0, sum_diffRow G0 G0] at e
      linarith
  obtain ⟨c, hF, hG⟩ := h.packed.rigid (fun i _ => by exact_mod_cast (h.fits i).1)
    (by exact_mod_cast h.posW) (by exact_mod_cast h.posH) (by exact_mod_cast h.area)
    (f := fun u => F (⌊u⌋₊ : ZMod m)) (g := fun v => G (⌊v⌋₊ : ZMod m)) (by simp [Fz])
    (by simp [Gz]) fun i _ => by
      simp only [← Nat.cast_add (R := ℝ), Nat.floor_natCast]
      exact sq i
  have hc : c = 0 := by
    have cancel {n : ℕ} (hn : 0 < n) (e : c * n = 0) : c = 0 :=
      (mul_eq_zero.mp e).resolve_right (by exact_mod_cast hn.ne')
    rcases hyp with hW | hH | ⟨i, hi⟩
    · refine cancel h.posW ?_
      rw [← hF W (Or.inr (Or.inl rfl)), Nat.floor_natCast, zero hW, Fz]
    · refine cancel h.posH ?_
      rw [← hG H (Or.inr (Or.inl rfl)), Nat.floor_natCast, zero hH, Gz]
    · refine cancel (h.fits i).1 ?_
      have e1 := hF _ (Or.inr (Or.inr ⟨i, mem_univ i, Or.inl rfl⟩))
      have e2 := hF _ (Or.inr (Or.inr ⟨i, mem_univ i, Or.inr rfl⟩))
      rw [← Nat.cast_add, Nat.floor_natCast, Nat.cast_add, zero hi, add_zero] at e2
      rw [Nat.floor_natCast, e2] at e1
      push_cast at e1
      linarith
  funext j
  rcases j with j | j
  · obtain ⟨u, hu, hl⟩ := exists_line j.2
    have := hF u hl
    rwa [Nat.floor_natCast, hu, Fw, hc, zero_mul] at this
  · obtain ⟨u, hu, hl⟩ := exists_line j.2
    have := hG u hl
    rwa [Nat.floor_natCast, hu, Gw, hc, zero_mul] at this

/-- **Moduli.** A rectangle is tiled by integer squares, equal ones allowed, and `m` divides `W`,
or `H`, or the side of some tile. Then `m` divides `D * g`, with `g` the gcd of the sides and
`0 < D ≤ choose k (k / 2)`, `k` the number of tiles whose side is not divisible by `m`. -/
theorem modulus_bound_rect (h : SquareTiling W H s x y) {m : ℕ}
    (hyp : m ∣ W ∨ m ∣ H ∨ ∃ i, m ∣ s i) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (nonmult m s).choose (nonmult m s / 2) ∧ m ∣ D * univ.gcd s := by
  classical
  obtain ⟨f, inj, hdet⟩ := exists_det_ne_zero _ (equations_injective h hyp)
  set B := (equations m W H s x y).submatrix f id with hB
  refine ⟨B.det.natAbs, Int.natAbs_pos.mpr hdet, ?_, ?_⟩
  · have h1 := abs_det_le_choose B (fun i => isDiff_diffRow _ _ _) fun i => isDiff_diffRow _ _ _
    rw [Int.abs_eq_natAbs] at h1
    have h2 : Fintype.card (residues m W s x ⊕ residues m H s y) ≤ nonmult m s :=
      (Fintype.card_le_of_injective f inj).trans_eq (Fintype.card_subtype _)
    exact (Int.ofNat_le.mp h1).trans
      ((Nat.choose_le_choose _ h2).trans (Nat.choose_le_middle _ _))
  · -- the residues solve the equations modulo `m`
    let v : residues m W s x ⊕ residues m H s y → ZMod m := Sum.elim Subtype.val Subtype.val
    have hv : B.map (Int.castRingHom (ZMod m)) *ᵥ v = 0 := by
      funext i
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, hB, submatrix_apply, equations,
        map_apply, Sum.elim_inl, Sum.elim_inr, v, id, eq_intCast, Pi.zero_apply]
      rw [sum_diffRow (F := fun c => c) left_eq_zero right_eq_zero,
        sum_diffRow (F := fun c => c) right_eq_zero left_eq_zero]
      push_cast
      ring
    have hkill : (B.det : ZMod m) • v = 0 := by
      have e := congrArg ((B.map (Int.castRingHom (ZMod m))).adjugate *ᵥ ·) hv
      simp only [mulVec_mulVec, adjugate_mul, mulVec_zero, smul_mulVec, one_mulVec] at e
      rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast] at e
    have hall (i : ι) : m ∣ B.det.natAbs * s i := by
      have k1 : (B.det : ZMod m) * (x i : ZMod m) = 0 := by
        by_cases hi : (x i : ZMod m) ∈ residues m W s x
        · exact congrFun hkill (.inl ⟨_, hi⟩)
        · rw [left_eq_zero hi, mul_zero]
      have k2 : (B.det : ZMod m) * ((x i + s i : ℕ) : ZMod m) = 0 := by
        by_cases hi : ((x i + s i : ℕ) : ZMod m) ∈ residues m W s x
        · exact congrFun hkill (.inl ⟨_, hi⟩)
        · rw [right_eq_zero hi, mul_zero]
      rw [Nat.cast_add, mul_add, k1, zero_add] at k2
      have k3 : (m : ℤ) ∣ B.det * s i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by
          rw [Int.cast_mul, Int.cast_natCast]
          exact k2)
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp k3
    have := Finset.dvd_gcd (s := univ) (f := fun i => B.det.natAbs * s i) fun i _ => hall i
    rwa [Finset.gcd_mul_left, normalize_eq] at this

/-- **Primes.** If a prime `p` divides `W`, or `H`, or the side of some tile, but not the sides of
all tiles, then `p ≤ choose k (k / 2) < 2 ^ k`, with `k` the number of tiles whose side is not
divisible by `p`. -/
theorem prime_le_rect (h : SquareTiling W H s x y) {p : ℕ} (pp : p.Prime)
    (hyp : p ∣ W ∨ p ∣ H ∨ ∃ i, p ∣ s i) (hn : ∃ i, ¬ p ∣ s i) :
    p ≤ (nonmult p s).choose (nonmult p s / 2) ∧
      (nonmult p s).choose (nonmult p s / 2) < 2 ^ nonmult p s := by
  obtain ⟨D, D0, D1, D2⟩ := modulus_bound_rect h hyp
  obtain ⟨i, hi⟩ := hn
  have hg : ¬ p ∣ univ.gcd s := fun hd => hi (hd.trans (Finset.gcd_dvd (mem_univ i)))
  exact ⟨(Nat.le_of_dvd D0 ((pp.dvd_mul.mp D2).resolve_right hg)).trans D1,
    middle_lt_two_pow (card_pos.mpr ⟨i, by simp [hi]⟩)⟩

/-- **Deletion.** Delete a set `A` of tiles, not all, from a tiled rectangle. The gcd of the
sides is multiplied by at most `choose |A| (|A| / 2)`. -/
theorem delete_factor_le_rect [DecidableEq ι] (h : SquareTiling W H s x y) {A : Finset ι}
    (hA : A ≠ univ) : ∃ q ≤ A.card.choose (A.card / 2), (univ \ A).gcd s = q * univ.gcd s := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ A := by
    by_contra! hc
    exact hA (eq_univ_iff_forall.mpr hc)
  obtain ⟨D, D0, D1, D2⟩ := modulus_bound_rect h (m := (univ \ A).gcd s)
    (Or.inr (Or.inr ⟨j, Finset.gcd_dvd (by simp [hj])⟩))
  obtain ⟨q, hq⟩ : univ.gcd s ∣ (univ \ A).gcd s := Finset.gcd_mono sdiff_subset
  have gpos : 0 < univ.gcd s :=
    Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (mem_univ j)) (h.fits j).1
  have hc : nonmult ((univ \ A).gcd s) s ≤ A.card := by
    refine card_le_card fun i hi => ?_
    by_contra hiA
    exact (mem_filter.mp hi).2 (Finset.gcd_dvd (by simp [hiA]))
  refine ⟨q, ?_, by rw [hq, mul_comm]⟩
  rw [hq, mul_comm] at D2
  exact (Nat.le_of_dvd D0 ((Nat.mul_dvd_mul_iff_right gpos).mp D2)).trans
    (D1.trans ((Nat.choose_le_choose _ hc).trans (Nat.choose_le_middle _ _)))

end TileGcd.Repeated
