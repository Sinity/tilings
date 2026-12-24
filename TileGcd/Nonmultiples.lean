module

public import TileGcd.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib

@[expose] public section

/-!
# Few nonmultiples force a small modulus

A rectangle is tiled by finitely many integer squares. Here, unlike in `Rect`, equal sides
are allowed, so tiles carry an index. Let `k` be the number of sides that are not multiples
of `m`. If `m` divides a side of the board, or the board is a square and `m` divides the side of
a tile, then `m` divides `D * g`, where `g` is the gcd of the sides and
`0 < D ≤ choose k (k / 2)`. The number `D` is the determinant of a reduced
Laplacian, with the board as an edge of weight `-1`.
-/

namespace TileGcd.Repeated
open Finset Matrix

/-! ## Determinants of difference rows -/

/-- A row `e_a - e_b`, where either term may be missing. -/
def IsDiff {n : Type*} [DecidableEq n] (r : n → ℤ) : Prop :=
  ∃ a b : Option n, ∀ j, r j = (if a = some j then 1 else 0) - (if b = some j then 1 else 0)

lemma IsDiff.comp {n l : Type*} [DecidableEq n] [DecidableEq l] {r : n → ℤ} (h : IsDiff r)
    {f : l → n} (hf : Function.Injective f) : IsDiff (r ∘ f) := by
  classical
  obtain ⟨a, b, h⟩ := h
  have key : ∀ c : Option n, ∃ c' : Option l, ∀ j, (c = some (f j) ↔ c' = some j) := by
    intro c
    by_cases hc : ∃ j, c = some (f j)
    · obtain ⟨j, rfl⟩ := hc
      exact ⟨some j, fun i => by simp [hf.eq_iff]⟩
    · exact ⟨none, fun j => by simpa using fun h => hc ⟨j, h⟩⟩
  obtain ⟨a', ha⟩ := key a
  obtain ⟨b', hb⟩ := key b
  exact ⟨a', b', fun j => by simp only [Function.comp, h, ha, hb]⟩

lemma det_diff_fin : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), (∀ i, IsDiff (M i)) →
    M.det ^ 2 ≤ 1 := by
  intro n
  induction n with
  | zero => intro M _; simp
  | succ n ih =>
    intro M h
    by_cases hex : ∃ i j, (∀ j', j' ≠ j → M i j' = 0) ∧ M i j ^ 2 ≤ 1
    · obtain ⟨i, j, h0, h1⟩ := hex
      rw [det_succ_row M i, sum_eq_single j (fun j' _ hj => by rw [h0 j' hj]; ring) (by simp)]
      have hm := ih (M.submatrix i.succAbove j.succAbove)
        (fun i' => (h (i.succAbove i')).comp Fin.succAbove_right_injective)
      have hs : ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [mul_pow, mul_pow, hs, one_mul]
      calc _ ≤ (1 : ℤ) * 1 := mul_le_mul h1 hm (sq_nonneg _) zero_le_one
        _ = 1 := by ring
    · push Not at hex
      have hz : M *ᵥ (fun _ => 1) = 0 := by
        funext i
        obtain ⟨a, b, hab⟩ := h i
        simp only [mulVec, dotProduct, mul_one, Pi.zero_apply, hab, sum_sub_distrib]
        rcases a with _ | a <;> rcases b with _ | b
        · simp
        · exact absurd (hex i b fun j' hj => by simp [hab, Ne.symm hj]) (by simp [hab])
        · exact absurd (hex i a fun j' hj => by simp [hab, Ne.symm hj]) (by simp [hab])
        · simp
      have : M.det = 0 := exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, fun e => by
        have := congrFun e 0; simp at this, hz⟩
      simp [this]

lemma det_diff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ)
    (h : ∀ i, IsDiff (M i)) : M.det ^ 2 ≤ 1 := by
  let e := (Fintype.equivFin n).symm
  rw [← det_submatrix_equiv_self e M]
  exact det_diff_fin _ _ fun i => (h (e i)).comp e.injective

/-- Cauchy–Binet, summed over all maps instead of over subsets. -/
lemma cauchy_binet {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (B : Matrix ι n ℤ) :
    ((Fintype.card n).factorial : ℤ) * (Bᵀ * B).det =
      ∑ f : n → ι, (B.submatrix f id).det ^ 2 := by
  have h1 : (Bᵀ * B).det = ∑ f : n → ι, (∏ i, B (f i) i) * (B.submatrix f id).det := by
    have hrow : (Bᵀ * B) = fun i => ∑ e, B e i • B e := by
      funext i j
      simp [Matrix.mul_apply, Finset.sum_apply]
    have hm := (detRowAlternating (R := ℤ) (n := n)).toMultilinearMap.map_sum
      (fun (i : n) (e : ι) => B e i • B e)
    have hs : ∀ f : n → ι, (detRowAlternating (R := ℤ) (n := n)).toMultilinearMap
        (fun i => B (f i) i • B (f i)) = (∏ i, B (f i) i) * (B.submatrix f id).det := by
      intro f
      rw [MultilinearMap.map_smul_univ, smul_eq_mul]
      rfl
    simp only [hs] at hm
    rw [← hm, hrow]
    rfl
  have h2 : ∀ σ : Equiv.Perm n, (Bᵀ * B).det =
      ∑ f : n → ι, ((Equiv.Perm.sign σ : ℤ) * ∏ i, B (f (σ i)) i) * (B.submatrix f id).det := by
    intro σ
    rw [h1, ← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl ι))]
    refine sum_congr rfl fun f _ => ?_
    have e1 : (B.submatrix ((Equiv.arrowCongr σ.symm (Equiv.refl ι)) f) id).det =
        (Equiv.Perm.sign σ : ℤ) * (B.submatrix f id).det := by
      have e0 : B.submatrix ((Equiv.arrowCongr σ.symm (Equiv.refl ι)) f) id =
          (B.submatrix f id).submatrix σ id := rfl
      rw [e0, det_permute]
      simp
    rw [e1]
    have e2 : ∀ i, (Equiv.arrowCongr σ.symm (Equiv.refl ι)) f i = f (σ i) := fun i => rfl
    simp only [e2]
    ring
  have h3 : ((Fintype.card n).factorial : ℤ) * (Bᵀ * B).det =
      ∑ _σ : Equiv.Perm n, (Bᵀ * B).det := by
    rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  rw [h3, sum_congr rfl fun σ _ => h2 σ, sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_mul, sq]
  congr 1
  rw [det_apply']
  rfl

/-- A Gram determinant of `k` difference rows is at most a binomial coefficient. -/
theorem det_gram_le {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (B : Matrix ι n ℤ) (h : ∀ i, IsDiff (B i)) :
    (Bᵀ * B).det ≤ ((Fintype.card ι).choose (Fintype.card n) : ℤ) := by
  classical
  have hle : ∑ f : n → ι, (B.submatrix f id).det ^ 2 ≤
      ∑ f : n → ι, if Function.Injective f then (1 : ℤ) else 0 := by
    refine sum_le_sum fun f _ => ?_
    split_ifs with hf
    · exact det_diff _ fun i => h (f i)
    · obtain ⟨i, j, hij, ne⟩ := Function.not_injective_iff.mp hf
      rw [det_zero_of_row_eq ne (by funext l; simp [hij])]
      simp
  have hcard : ∑ f : n → ι, (if Function.Injective f then (1 : ℤ) else 0) =
      ((Fintype.card n).factorial * (Fintype.card ι).choose (Fintype.card n) : ℕ) := by
    rw [sum_boole, ← Nat.descFactorial_eq_factorial_mul_choose, ← Fintype.card_embedding_eq,
      ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding n ι)]
  rw [← cauchy_binet, hcard] at hle
  push_cast at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Nat.factorial_pos _)

/-! ## The graph lemma -/

private lemma swap3 {α β : Type*} [Fintype α] [Fintype β] (g : α → α → β → ℝ) :
    ∑ x, ∑ y, ∑ i, g x y i = ∑ i, ∑ x, ∑ y, g x y i := by
  rw [sum_comm (s := (univ : Finset β))]
  exact sum_congr rfl fun x _ => sum_comm

section graph
variable {V ι : Type*} {R : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  [CommRing R]

/-- Edges `a i — b i` carry a flow `s` of strength `w` from `a₀` to `b₀` which
is also the difference of a potential `t` in the ring `R`. If the energy of
the flow is less than `w ^ 2`, a small positive integer kills all `s i` in `R`. -/
theorem graph_bound (a b : ι → V) (a₀ b₀ : V) (s : ι → ℤ) (w : ℤ) (t : V → R)
    (flow : ∀ φ : V → ℤ, ∑ i, s i * (φ (b i) - φ (a i)) = w * (φ b₀ - φ a₀))
    (energy : a₀ = b₀ ∨ ∑ i, s i ^ 2 < w ^ 2)
    (pot : ∀ i, t (b i) - t (a i) = s i) (pot₀ : t b₀ - t a₀ = w) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card ι).choose (Fintype.card ι / 2) ∧
      ∀ i, (D : R) * s i = 0 := by
  classical
  let r : V → V → Prop := fun u v => (∃ i, u = a i ∧ v = b i) ∨ (u = a₀ ∧ v = b₀)
  let q : Setoid V := Relation.EqvGen.setoid r
  let root : V → V := fun v => (Quotient.mk q v).out
  have hroot : ∀ u v, r u v → root u = root v := fun u v h =>
    congrArg Quotient.out (Quotient.sound (Relation.EqvGen.rel _ _ h))
  have hidem : ∀ v, root (root v) = root v := fun v =>
    congrArg Quotient.out (Quotient.out_eq (Quotient.mk q v))
  have hconst : ∀ {X : Type} (F : V → X), (∀ u v, r u v → F u = F v) → ∀ v, F (root v) = F v := by
    intro X F hF v
    have gen : ∀ u v, Relation.EqvGen r u v → F u = F v := by
      intro u v h
      induction h with
      | rel _ _ h => exact hF _ _ h
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
    exact gen _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk q v)))
  let N := {v : V // root v ≠ v}
  let row : V → V → N → ℤ := fun u v x => (if v = x.1 then 1 else 0) - (if u = x.1 then 1 else 0)
  have hdiff : ∀ u v, IsDiff (row u v) := by
    intro u v
    have key : ∀ c : V, ∃ c' : Option N, ∀ x : N, (c = x.1 ↔ c' = some x) := by
      intro c
      by_cases hc : root c ≠ c
      · exact ⟨some ⟨c, hc⟩, fun x => by rw [Option.some_inj, Subtype.ext_iff]⟩
      · exact ⟨none, fun x => by
          simp only [reduceCtorEq, iff_false]
          rintro rfl
          exact hc x.2⟩
    obtain ⟨v', hv⟩ := key v
    obtain ⟨u', hu⟩ := key u
    exact ⟨v', u', fun x => by simp only [row, hv, hu]⟩
  -- pairing a row with a function that vanishes at the roots
  have pair : ∀ {A : Type} [CommRing A] (F : V → A), (∀ v, root v = v → F v = 0) → ∀ u v,
      ∑ x : N, ((row u v x : ℤ) : A) * F x.1 = F v - F u := by
    intro A _ F hF u v
    have one : ∀ c : V, ∑ x : N, (if c = x.1 then F x.1 else 0) = F c := by
      intro c
      by_cases hc : root c ≠ c
      · rw [sum_eq_single (⟨c, hc⟩ : N)]
        · simp
        · intro x _ hx
          rw [ite_eq_right]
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
  let c : N → ℤ := row a₀ b₀
  let M : Matrix N N ℤ := Bᵀ * B - vecMulVec c c
  let Mr : Matrix N N ℝ := M.map (Int.castRingHom ℝ)
  have ent : ∀ x y, M x y = ∑ i, B i x * B i y - c x * c y := by
    intro x y
    simp [M, Matrix.mul_apply, vecMulVec_apply]
  have symm : ∀ x y, M x y = M y x := by
    intro x y
    rw [ent, ent]
    simp only [mul_comm]
  -- positivity
  have posdef : Mr.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · ext x y
      simp [Mr, symm x y]
    intro f hf
    let F : V → ℝ := fun v => if h : root v ≠ v then f ⟨v, h⟩ else 0
    have F0 : ∀ v, root v = v → F v = 0 := fun v h => by simp [F, h]
    have Fx : ∀ x : N, F x.1 = f x := fun x => dite_eq_left x.2
    have quad : star f ⬝ᵥ (Mr *ᵥ f) = ∑ i, (F (b i) - F (a i)) ^ 2 - (F b₀ - F a₀) ^ 2 := by
      have e1 : ∀ u v, ∑ x : N, ((row u v x : ℤ) : ℝ) * f x = F v - F u := by
        intro u v
        rw [← pair F F0 u v]
        exact sum_congr rfl fun x _ => by rw [Fx]
      have e2 : ∀ u v, ∑ x : N, ∑ y : N, f x * (((row u v x : ℤ) : ℝ) * (row u v y : ℤ) * f y) =
          (F v - F u) ^ 2 := by
        intro u v
        rw [← e1 u v, sq, sum_mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      have e3 : star f ⬝ᵥ (Mr *ᵥ f) = ∑ x : N, ∑ y : N,
          (∑ i, f x * (((B i x : ℤ) : ℝ) * (B i y : ℤ) * f y) -
            f x * (((c x : ℤ) : ℝ) * (c y : ℤ) * f y)) := by
        simp only [dotProduct, mulVec, mul_sum, Pi.star_apply, star_trivial]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        have : Mr x y = ∑ i, ((B i x : ℤ) : ℝ) * (B i y : ℤ) - (c x : ℤ) * (c y : ℤ) := by
          simp only [Mr, Matrix.map_apply, ent, Int.coe_castRingHom]
          push_cast
          rfl
        rw [this, sub_mul, mul_sub, sum_mul, mul_sum]
      rw [e3]
      simp only [sum_sub_distrib]
      rw [e2 a₀ b₀]
      congr 1
      have e4 : ∑ i, (F (b i) - F (a i)) ^ 2 = ∑ i, ∑ x : N, ∑ y : N,
          f x * (((B i x : ℤ) : ℝ) * (B i y : ℤ) * f y) :=
        sum_congr rfl fun i _ => (e2 (a i) (b i)).symm
      rw [e4]
      exact swap3 fun x y i => f x * (((B i x : ℤ) : ℝ) * (B i y : ℤ) * f y)
    rw [quad]
    have flowR : ∑ i, (s i : ℝ) * (F (b i) - F (a i)) = w * (F b₀ - F a₀) := by
      have basis : ∀ G : V → ℝ, ∀ v, G v = ∑ u, G u * ((if v = u then (1 : ℤ) else 0 : ℤ) : ℝ) := by
        intro G v; simp
      have hu : ∀ u, ∑ i, (s i : ℝ) * (((if b i = u then (1 : ℤ) else 0 : ℤ) : ℝ) -
          ((if a i = u then (1 : ℤ) else 0 : ℤ) : ℝ)) =
          w * (((if b₀ = u then (1 : ℤ) else 0 : ℤ) : ℝ) -
            ((if a₀ = u then (1 : ℤ) else 0 : ℤ) : ℝ)) := by
        intro u
        exact_mod_cast flow (fun v => if v = u then 1 else 0)
      have hl : ∀ u v, F v - F u = ∑ z, F z * (((if v = z then (1 : ℤ) else 0 : ℤ) : ℝ) -
          ((if u = z then (1 : ℤ) else 0 : ℤ) : ℝ)) := by
        intro u v
        rw [basis F v, basis F u, ← sum_sub_distrib]
        exact sum_congr rfl fun z _ => by ring
      calc _ = ∑ i, ∑ z, F z * ((s i : ℝ) * (((if b i = z then (1 : ℤ) else 0 : ℤ) : ℝ) -
              ((if a i = z then (1 : ℤ) else 0 : ℤ) : ℝ))) := by
            refine sum_congr rfl fun i _ => ?_
            rw [hl (a i) (b i), mul_sum]
            exact sum_congr rfl fun z _ => by ring
        _ = ∑ z, F z * (w * (((if b₀ = z then (1 : ℤ) else 0 : ℤ) : ℝ) -
              ((if a₀ = z then (1 : ℤ) else 0 : ℤ) : ℝ))) := by
            rw [sum_comm]
            refine sum_congr rfl fun z _ => ?_
            rw [← mul_sum, hu z]
        _ = _ := by
            rw [hl a₀ b₀, mul_sum]
            exact sum_congr rfl fun z _ => by ring
    have T0 : 0 ≤ ∑ i, (F (b i) - F (a i)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    by_cases hd : F b₀ - F a₀ = 0
    · rw [hd]
      by_contra hneg
      have hz : ∑ i, (F (b i) - F (a i)) ^ 2 = 0 := by
        refine le_antisymm ?_ T0
        simpa using not_lt.mp hneg
      have hz' := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (F (b i) - F (a i))).mp hz
      have hc : ∀ u v, r u v → F u = F v := by
        rintro u v (⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · have := pow_eq_zero_iff (two_ne_zero) |>.mp (hz' i (mem_univ i)); linarith
        · linarith
      refine hf (funext fun x => ?_)
      rw [← Fx, ← hconst F hc x.1, F0 _ (hidem _)]
      rfl
    · have ne : a₀ ≠ b₀ := by rintro rfl; exact hd (sub_self _)
      have en : (∑ i, (s i : ℝ) ^ 2) < (w : ℝ) ^ 2 := by exact_mod_cast energy.resolve_left ne
      have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => (s i : ℝ)) (fun i => F (b i) - F (a i))
      rw [flowR] at cs
      have S0 : 0 ≤ ∑ i, (s i : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have d2 : 0 < (F b₀ - F a₀) ^ 2 := by positivity
      by_contra hneg
      have hle : ∑ i, (F (b i) - F (a i)) ^ 2 ≤ (F b₀ - F a₀) ^ 2 := by linarith
      have h1 := mul_le_mul_of_nonneg_left hle S0
      have h2 := mul_lt_mul_of_pos_right en d2
      rw [mul_pow] at cs
      exact absurd (cs.trans h1) (not_le.mpr h2)
  have detcast : Mr.det = (M.det : ℝ) := by
    have := (Int.castRingHom ℝ).map_det M
    simpa [Mr] using this.symm
  have dpos : 0 < M.det := by
    have := posdef.det_pos
    rw [detcast] at this
    exact_mod_cast this
  -- the board edge only lowers the determinant
  have dle : M.det ≤ (Bᵀ * B).det := by
    let cr : N → ℝ := fun x => (c x : ℝ)
    have e : ((Bᵀ * B).map (Int.castRingHom ℝ)) =
        Mr + replicateCol Unit cr * replicateRow Unit cr := by
      ext x y
      simp [Mr, M, cr, Matrix.mul_apply, vecMulVec_apply]
    have hdet : (((Bᵀ * B).det : ℤ) : ℝ) = Mr.det * (1 + cr ⬝ᵥ (Mr⁻¹ *ᵥ cr)) := by
      have h1 := (Int.castRingHom ℝ).map_det (Bᵀ * B)
      have h2 : (Int.castRingHom ℝ).mapMatrix (Bᵀ * B) =
        Mr + replicateCol Unit cr * replicateRow Unit cr := e
      rw [h2, det_add_replicateCol_mul_replicateRow (by simpa using posdef.det_pos.ne')] at h1
      simp only [Int.coe_castRingHom] at h1
      rw [h1]
      congr 1
      simp [Matrix.mul_apply, dotProduct, mulVec, replicateRow, replicateCol, sum_mul, mul_sum,
        mul_assoc]
      rw [sum_comm]
    have hinv : 0 ≤ cr ⬝ᵥ (Mr⁻¹ *ᵥ cr) := by
      simpa using posdef.inv.posSemidef.dotProduct_mulVec_nonneg cr
    have : (M.det : ℝ) ≤ ((Bᵀ * B).det : ℤ) := by
      rw [hdet, detcast]
      have h0 : (0 : ℝ) < M.det := by exact_mod_cast dpos
      exact le_mul_of_one_le_right h0.le (by linarith)
    exact_mod_cast this
  -- the potential, normalized to vanish at the roots, is in the kernel
  let T : V → R := fun v => t v - t (root v)
  have T0 : ∀ v, root v = v → T v = 0 := fun v h => by simp [T, h]
  have Te : ∀ i, T (b i) - T (a i) = s i := by
    intro i
    simp only [T, hroot _ _ (Or.inl ⟨i, rfl, rfl⟩), ← pot i]
    ring
  have Te₀ : T b₀ - T a₀ = w := by
    simp only [T, hroot _ _ (Or.inr ⟨rfl, rfl⟩), ← pot₀]
    ring
  let MR : Matrix N N R := M.map (Int.castRingHom R)
  let TN : N → R := fun x => T x.1
  have ker : MR *ᵥ TN = 0 := by
    funext x
    have e1 : (MR *ᵥ TN) x = ∑ i, ((B i x : ℤ) : R) * ∑ y : N, ((B i y : ℤ) : R) * T y.1 -
        ((c x : ℤ) : R) * ∑ y : N, ((c y : ℤ) : R) * T y.1 := by
      simp only [mulVec, dotProduct, MR, TN, Matrix.map_apply, ent, Int.coe_castRingHom]
      push_cast
      simp only [sub_mul, sum_sub_distrib, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    rw [e1, pair T T0 a₀ b₀, sum_congr rfl fun i _ => by rw [pair T T0 (a i) (b i), Te i], Te₀]
    have h := flow (fun v => if v = x.1 then 1 else 0)
    have h' := congrArg (Int.cast : ℤ → R) h
    push_cast at h'
    simp only [Pi.zero_apply, B, c, row]
    push_cast
    rw [sub_eq_zero]
    calc _ = _ := sum_congr rfl fun i _ => mul_comm _ _
      _ = _ := h'
      _ = _ := mul_comm _ _
  have kill : ∀ v, (M.det : R) * T v = 0 := by
    have hd : MR.det = (M.det : R) := by
      have := (Int.castRingHom R).map_det M
      simpa [MR] using this.symm
    have h1 : MR.det • TN = 0 := by
      have := congrArg (fun z => MR.adjugate *ᵥ z) ker
      simpa [mulVec_mulVec, adjugate_mul, smul_mulVec] using this
    intro v
    by_cases hv : root v = v
    · rw [T0 v hv, mul_zero]
    · have := congrFun h1 ⟨v, hv⟩
      rw [hd] at this
      simpa [TN] using this
  refine ⟨M.det.toNat, by omega, ?_, ?_⟩
  · have h1 := dle.trans (det_gram_le B fun i => hdiff _ _)
    have h2 := Nat.choose_le_middle (Fintype.card N) (Fintype.card ι)
    omega
  · intro i
    have : ((M.det.toNat : ℕ) : R) = (M.det : R) := by
      have h : ((M.det.toNat : ℕ) : ℤ) = M.det := Int.toNat_of_nonneg dpos.le
      calc ((M.det.toNat : ℕ) : R) = (((M.det.toNat : ℕ) : ℤ) : R) := (Int.cast_natCast _).symm
        _ = _ := by rw [h]
    rw [this, ← Te i, mul_sub, kill, kill, sub_zero]

end graph

/-! ## Tilings -/

/-- A tiling of the `W × H` rectangle by squares with integer sides and
corners. Tiles are indexed by `ι`; equal sides are allowed. -/
structure SquareTiling {ι : Type*} [Fintype ι] (W H : ℕ) (s x y : ι → ℕ) : Prop where
  posW : 0 < W
  posH : 0 < H
  fits : ∀ i, 0 < s i ∧ x i + s i ≤ W ∧ y i + s i ≤ H
  apart : ∀ i j, i ≠ j →
    x i + s i ≤ x j ∨ x j + s j ≤ x i ∨ y i + s i ≤ y j ∨ y j + s j ≤ y i
  area : ∑ i, s i ^ 2 = W * H

variable {ι : Type*} [Fintype ι] {W H : ℕ} {s x y : ι → ℕ}

theorem SquareTiling.swap (h : SquareTiling W H s x y) : SquareTiling H W s y x :=
  ⟨h.posH, h.posW, fun i => by have := h.fits i; omega,
   fun i j ne => by have := h.apart i j ne; omega, by rw [h.area, mul_comm]⟩

private lemma tele (φ : ℕ → ℤ) (a i : ℕ) :
    ∑ q ∈ Ico a (a + i), (φ (q + 1) - φ q) = φ (a + i) - φ a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, sum_Ico_succ_top (Nat.le_add_right a i), ih]
    ring

/-- For every function `φ` of the height, its increments along the tiles
weighted by the sides add up to the increment along the board. -/
theorem SquareTiling.potential (h : SquareTiling W H s x y) (φ : ℕ → ℤ) :
    ∑ i, (s i : ℤ) * (φ (y i + s i) - φ (y i)) = (W : ℤ) * (φ H - φ 0) := by
  classical
  let cells : ι → Finset (ℕ × ℕ) := fun i => Ico (x i) (x i + s i) ×ˢ Ico (y i) (y i + s i)
  have disj : ((univ : Finset ι) : Set ι).PairwiseDisjoint cells := by
    intro i _ j _ ne
    have sep := h.apart i j ne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨p, q⟩ u v
    simp only [cells, mem_product, mem_Ico] at u v
    omega
  have cover : univ.biUnion cells = range W ×ˢ range H := by
    refine eq_of_subset_of_card_le ?_ ?_
    · rintro ⟨p, q⟩ hp
      obtain ⟨i, -, e⟩ := mem_biUnion.mp hp
      have := h.fits i
      simp only [cells, mem_product, mem_Ico] at e
      simp only [mem_product, mem_range]
      omega
    · rw [card_biUnion disj, card_product, card_range, card_range, ← h.area]
      exact sum_le_sum fun i _ => by simp [cells, card_product, Nat.card_Ico, sq]
  have e := congrArg (fun C : Finset (ℕ × ℕ) => ∑ u ∈ C, (φ (u.2 + 1) - φ u.2)) cover
  simp only [sum_biUnion disj, cells, sum_product, sum_const, Nat.card_Ico, card_range,
    Nat.add_sub_cancel_left, tele, sum_range_sub, nsmul_eq_mul] at e
  exact e

/-- The number of tiles whose side is not a multiple of `m`. -/
def nonmult (m : ℕ) (s : ι → ℕ) : ℕ := (univ.filter fun i => ¬ m ∣ s i).card

private lemma core (h : SquareTiling W H s x y) {m : ℕ} (hm : 0 < m)
    (hyp : m ∣ H ∨ (W ≡ H [MOD m] ∧ H ≤ W ∧ ∃ i, m ∣ s i)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (nonmult m s).choose (nonmult m s / 2) ∧ m ∣ D * univ.gcd s := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let K := {i : ι // ¬ m ∣ s i}
  have zero : ∀ i, m ∣ s i → ((s i : ℕ) : ZMod m) = 0 := fun i hi =>
    (ZMod.natCast_eq_zero_iff _ _).mpr hi
  have split : ∀ g : ι → ℤ, (∀ i, m ∣ s i → g i = 0) → ∑ i : K, g i.1 = ∑ i, g i := by
    intro g hg
    rw [← sum_subtype (univ.filter fun i => ¬ m ∣ s i) (by simp) g, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact (hg i hi).symm
    · rfl
  have flow : ∀ φ : ZMod m → ℤ, ∑ i : K, ((s i.1 : ℕ) : ℤ) *
      (φ ((y i.1 + s i.1 : ℕ) : ZMod m) - φ ((y i.1 : ℕ) : ZMod m)) =
      (W : ℤ) * (φ ((H : ℕ) : ZMod m) - φ ((0 : ℕ) : ZMod m)) := by
    intro φ
    rw [← h.potential fun v => φ (v : ZMod m)]
    refine split (fun i => ((s i : ℕ) : ℤ) *
      (φ ((y i + s i : ℕ) : ZMod m) - φ ((y i : ℕ) : ZMod m))) fun i hi => ?_
    simp [Nat.cast_add, zero i hi]
  have main : ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card K).choose (Fintype.card K / 2) ∧
      ∀ i : K, (D : ZMod m) * (((s i.1 : ℕ) : ℤ) : ZMod m) = 0 := by
    rcases hyp with hH | ⟨hWH, hle, j, hj⟩
    · have hH0 : ((H : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by
        simpa using (ZMod.natCast_eq_zero_iff H m).mpr hH
      refine graph_bound (fun i : K => ((y i.1 : ℕ) : ZMod m))
        (fun i : K => ((y i.1 + s i.1 : ℕ) : ZMod m)) ((0 : ℕ) : ZMod m) ((0 : ℕ) : ZMod m)
        (fun i => ((s i.1 : ℕ) : ℤ)) 0 id ?_ (Or.inl rfl) (fun i => by simp) (by simp)
      intro φ
      rw [flow φ, hH0]
      ring
    · refine graph_bound (fun i : K => ((y i.1 : ℕ) : ZMod m))
        (fun i : K => ((y i.1 + s i.1 : ℕ) : ZMod m)) ((0 : ℕ) : ZMod m) ((H : ℕ) : ZMod m)
        (fun i => ((s i.1 : ℕ) : ℤ)) W id flow (Or.inr ?_) (fun i => by simp) ?_
      · have e1 : ∑ i : K, ((s i.1 : ℕ) : ℤ) ^ 2 =
            ∑ i ∈ univ.filter (fun i => ¬ m ∣ s i), ((s i : ℕ) : ℤ) ^ 2 :=
          (sum_subtype (univ.filter fun i => ¬ m ∣ s i) (by simp)
            (fun i => ((s i : ℕ) : ℤ) ^ 2)).symm
        have e2 : ∑ i ∈ univ.filter (fun i => ¬ m ∣ s i), ((s i : ℕ) : ℤ) ^ 2 <
            ∑ i, ((s i : ℕ) : ℤ) ^ 2 := by
          refine sum_lt_sum_of_subset (filter_subset _ _) (mem_univ j) (by simp [hj]) ?_
            fun i _ _ => sq_nonneg _
          have := (h.fits j).1
          positivity
        have e3 : ∑ i, ((s i : ℕ) : ℤ) ^ 2 = (W : ℤ) * H := by exact_mod_cast h.area
        have e4 : (W : ℤ) * H ≤ (W : ℤ) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
        rw [e1]
        linarith
      · have := (ZMod.natCast_eq_natCast_iff W H m).mpr hWH
        simp [this]
  obtain ⟨D, D0, D1, D2⟩ := main
  have hcard : Fintype.card K = nonmult m s := Fintype.card_subtype _
  rw [hcard] at D1
  refine ⟨D, D0, D1, ?_⟩
  have hall : ∀ i, m ∣ D * s i := by
    intro i
    by_cases hi : m ∣ s i
    · exact hi.mul_left _
    · have := D2 ⟨i, hi⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simpa using this
  have := Finset.dvd_gcd (s := univ) (f := fun i => D * s i) fun i _ => hall i
  rwa [Finset.gcd_mul_left, normalize_eq] at this

/-- **Moduli.** A rectangle is tiled by integer squares, and one of these
holds: `m` divides `W`; `m` divides `H`; or `W ≡ H` modulo `m` and `m` divides
the side of some tile. Then `m` divides `D * g`, with `g` the gcd of the sides
and `0 < D ≤ choose k (k / 2)`, `k` the number of sides not divisible by `m`. -/
theorem modulus_bound (h : SquareTiling W H s x y) {m : ℕ} (hm : 0 < m)
    (hyp : m ∣ W ∨ m ∣ H ∨ (W ≡ H [MOD m] ∧ ∃ i, m ∣ s i)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (nonmult m s).choose (nonmult m s / 2) ∧ m ∣ D * univ.gcd s := by
  rcases hyp with hW | hH | ⟨e, hi⟩
  · exact core h.swap hm (Or.inl hW)
  · exact core h hm (Or.inl hH)
  · rcases le_total H W with hle | hle
    · exact core h hm (Or.inr ⟨e, hle, hi⟩)
    · exact core h.swap hm (Or.inr ⟨e.symm, hle, hi⟩)

lemma middle_lt_two_pow {k : ℕ} (hk : 0 < k) : k.choose (k / 2) < 2 ^ k := by
  rw [← Nat.sum_range_choose]
  have h2 : k.choose k + k.choose (k / 2) ≤ ∑ i ∈ range (k + 1), k.choose i := by
    rw [sum_range_succ, add_comm]
    exact Nat.add_le_add_right (single_le_sum (f := fun i => k.choose i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : k / 2 < k))) _
  have := Nat.choose_self k
  omega

/-- **Primes.** If a prime `p` divides `W` or `H`, or `W ≡ H` and `p` divides
some side, and `p` does not divide all sides, then `p ≤ choose k (k / 2)`. -/
theorem prime_le (h : SquareTiling W H s x y) {p : ℕ} (pp : p.Prime)
    (hyp : p ∣ W ∨ p ∣ H ∨ (W ≡ H [MOD p] ∧ ∃ i, p ∣ s i)) (hn : ∃ i, ¬ p ∣ s i) :
    p ≤ (nonmult p s).choose (nonmult p s / 2) := by
  obtain ⟨D, D0, D1, D2⟩ := modulus_bound h pp.pos hyp
  obtain ⟨i, hi⟩ := hn
  have hg : ¬ p ∣ univ.gcd s := fun hd => hi (hd.trans (Finset.gcd_dvd (mem_univ i)))
  exact (Nat.le_of_dvd D0 ((pp.dvd_mul.mp D2).resolve_right hg)).trans D1

/-- **Squares.** If a prime divides the side of the board or of some tile, but
not of all tiles, then it is less than `2 ^ k`. -/
theorem prime_lt_two_pow {n : ℕ} (h : SquareTiling n n s x y) {p : ℕ} (pp : p.Prime)
    (hyp : p ∣ n ∨ ∃ i, p ∣ s i) (hn : ∃ i, ¬ p ∣ s i) : p < 2 ^ nonmult p s := by
  have h1 := prime_le h pp (hyp.imp_right fun hi => Or.inr ⟨rfl, hi⟩) hn
  obtain ⟨i, hi⟩ := hn
  exact h1.trans_lt (middle_lt_two_pow (card_pos.mpr ⟨i, by simp [hi]⟩))

/-- **Deletion.** Delete a set `A` of tiles, not all, from a tiled square. The
gcd of the sides is multiplied by at most `choose |A| (|A| / 2)`. -/
theorem delete_factor_le [DecidableEq ι] {n : ℕ} (h : SquareTiling n n s x y) {A : Finset ι}
    (hA : A ≠ univ) : ∃ D : ℕ, 0 < D ∧ D ≤ A.card.choose (A.card / 2) ∧
      (univ \ A).gcd s ∣ D * univ.gcd s := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ A := by
    by_contra hc
    push Not at hc
    exact hA (eq_univ_iff_forall.mpr hc)
  have hjm : j ∈ univ \ A := by simp [hj]
  have hd : (univ \ A).gcd s ∣ s j := Finset.gcd_dvd hjm
  obtain ⟨D, D0, D1, D2⟩ := modulus_bound h (Nat.pos_of_dvd_of_pos hd (h.fits j).1)
    (Or.inr (Or.inr ⟨rfl, j, hd⟩))
  refine ⟨D, D0, D1.trans ?_, D2⟩
  have hc : nonmult ((univ \ A).gcd s) s ≤ A.card := by
    refine card_le_card fun i hi => ?_
    by_contra hiA
    exact (mem_filter.mp hi).2 (Finset.gcd_dvd (by simp [hiA]))
  exact (Nat.choose_le_choose _ hc).trans (Nat.choose_le_middle _ _)

end TileGcd.Repeated
