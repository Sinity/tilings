module

public import Repeats.Link
public import Repeats.Cylinder
public import Repeats.NoHalf
import Mathlib.Tactic.Linarith

/-!
# Finitely many shared sides

The results for a family of triangles in the complex plane: Lemma 9, the two cases, and Theorem 7.
Far out, a tiling in which finitely many pairs of triangles share a side contains a half-plane or
is a cylinder. The bound on the number of triangles with the same side excludes the half-plane, and
on a cylinder the sides have density zero.
-/

@[expose] public section

namespace Repeats
variable {ι : Type*} {isUp : ι → Bool} {pos : ι → ℂ} {side : ι → ℕ}

/-- A set of density zero misses some positive number. -/
theorem Sparse.exists_notMem {S : Set ℕ} (h : Sparse S) : ∃ n, 1 ≤ n ∧ n ∉ S := by
  by_contra hc
  have all : ∀ n, 1 ≤ n → n ∈ S := fun n hn => by_contra fun hS => hc ⟨n, hn, hS⟩
  obtain ⟨N₀, hN⟩ := h (1 / 2) (by norm_num)
  have key := hN (N₀ + 1) (by omega)
  have e : S ∩ Set.Icc 1 (N₀ + 1) = (Finset.Icc 1 (N₀ + 1) : Finset ℕ) := by
    rw [Finset.coe_Icc]
    exact Set.inter_eq_right.2 fun n hn => all n hn.1
  rw [e, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel] at key
  push_cast at key
  have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  linarith

/-- **Lemma 9.** If finitely many pairs of triangles share a side, then six triangles meet at
finitely many points only, and apart from finitely many triangles all sides lie in regular
segments. -/
theorem IsTiling.regular_segments (h : IsTiling isUp pos side)
    (fin : {q : ι × ι | Shares isUp pos side q.1 q.2}.Finite) : {v | h.tiling.Six v}.Finite ∧
      {i | ∃ F, h.tiling.Flag i F ∧ ¬h.tiling.InRegular i F}.Finite :=
  ⟨Tiling.finite_six (h.finite_final fin), Tiling.regular_segments (h.finite_final fin)⟩

/-- **The two cases.** -/
theorem IsTiling.halfPlane_or_cylinder (h : IsTiling isUp pos side)
    (fin : {q : ι × ι | Shares isUp pos side q.1 q.2}.Finite) :
    Nonempty h.tiling.HalfPlane ∨ h.tiling.Cylinder :=
  Tiling.halfPlane_or_cylinder (h.finite_final fin)

/-- If every side is used at most `M` times and finitely many pairs of triangles share a side, then
the tiling is a cylinder. -/
theorem IsTiling.cylinder {M : ℕ} (h : IsTiling isUp pos side)
    (bound : ∀ n, {i | side i = n}.encard ≤ M)
    (fin : {q : ι × ι | Shares isUp pos side q.1 q.2}.Finite) : h.tiling.Cylinder :=
  (h.halfPlane_or_cylinder fin).resolve_left fun ⟨H⟩ =>
    H.false_of_bound fun n => Set.encard_le_coe_iff_finite_ncard_le.1 (bound n)

/-- **Theorem 7 (a).** If every side is used at most `M` times and finitely many pairs of triangles
share a side, then the sides that occur have density zero. -/
theorem IsTiling.sparse {M : ℕ} (h : IsTiling isUp pos side)
    (bound : ∀ n, {i | side i = n}.encard ≤ M)
    (fin : {q : ι × ι | Shares isUp pos side q.1 q.2}.Finite) : Sparse {n | ∃ i, side i = n} :=
  (h.cylinder bound fin).sparse (h.finite_final fin)

/-- **Theorem 7 (b).** If every side is used at most `M` times and every side occurs, then
infinitely many pairs of triangles share a side. -/
theorem IsTiling.infinite_shares {M : ℕ} (h : IsTiling isUp pos side)
    (bound : ∀ n, {i | side i = n}.encard ≤ M) (all : ∀ n, 1 ≤ n → ∃ i, side i = n) :
    {q : ι × ι | Shares isUp pos side q.1 q.2}.Infinite :=
  fun fin => by
    obtain ⟨n, hn, hS⟩ := (h.sparse bound fin).exists_notMem
    exact hS (all n hn)

/-- Two different corners of a triangle have the distance of its side. -/
theorem dist_of_mem_corners {b : Bool} {p z w : ℂ} {n : ℕ} (hz : z ∈ corners b p n)
    (hw : w ∈ corners b p n) (ne : z ≠ w) : dist z w = n := by
  cases b
  · obtain ⟨h₁, h₂, h₃⟩ := Triangles.down_equilateral p n
    rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | exact absurd rfl ne | assumption | (rw [dist_comm]; assumption)
  · obtain ⟨h₁, h₂, h₃⟩ := Triangles.up_equilateral p n
    rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | exact absurd rfl ne | assumption | (rw [dist_comm]; assumption)

/-- Triangles that share a side have equal sides. -/
theorem Shares.side_eq {i j : ι} (h : Shares isUp pos side i j) : side i = side j := by
  obtain ⟨-, z, w, ne, zi, wi, zj, wj⟩ := h
  have e := (dist_of_mem_corners zi wi ne).symm.trans (dist_of_mem_corners zj wj ne)
  exact_mod_cast e

/-- **Theorem 7 (b), the last sentence.** If every side is used at most `M` times and every side
occurs, then infinitely many sides are used more than once. -/
theorem IsTiling.infinite_repeated {M : ℕ} (h : IsTiling isUp pos side)
    (bound : ∀ n, {i | side i = n}.encard ≤ M) (all : ∀ n, 1 ≤ n → ∃ i, side i = n) :
    {n | ∃ i j, i ≠ j ∧ side i = n ∧ side j = n}.Infinite := fun fin =>
  h.infinite_shares bound all ((fin.biUnion fun n _ =>
    (Set.finite_of_encard_le_coe (bound n)).prod (Set.finite_of_encard_le_coe (bound n))).subset
      fun q hq => Set.mem_biUnion (x := side q.1) ⟨q.1, q.2, hq.1, rfl, hq.side_eq.symm⟩
        ⟨rfl, hq.side_eq.symm⟩)

end Repeats
