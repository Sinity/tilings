module

public import Repeats.Link
public import Repeats.Segments
public import Triangles.Basic

/-!
# Lemma 9 of "Every triangle twice"

The statement `lemma_nine` of `Check/TriangleRepeats.lean` without its proof, for Comparator. It uses
definitions from `Repeats/`, so this file imports them.
-/

@[expose] public section


namespace RepeatsCheck

open Set

/-- The closed triangle of side `n` at `p`, pointing up or down. -/
noncomputable def tri (b : Bool) (p : ℂ) (n : ℕ) : Set ℂ :=
  if b then Triangles.up p n else Triangles.down p n

/-- Its corners: `p`, `p + n`, `p + n ω` if it points up and `p`, `p - n`, `p - n ω` if it points
down. -/
noncomputable def corners (b : Bool) (p : ℂ) (n : ℕ) : Set ℂ :=
  if b then {p, p + n, p + n * Triangles.ω} else {p, p - n, p - n * Triangles.ω}

variable {ι : Type*} (isUp : ι → Bool) (pos : ι → ℂ) (side : ι → ℕ)

/-- The triangles `i` and `j` have two corners in common, that is, they share a side. -/
def Shares (i j : ι) : Prop :=
  i ≠ j ∧ ∃ z w, z ≠ w ∧ z ∈ corners (isUp i) (pos i) (side i) ∧
    w ∈ corners (isUp i) (pos i) (side i) ∧ z ∈ corners (isUp j) (pos j) (side j) ∧
    w ∈ corners (isUp j) (pos j) (side j)

/-- The triangles have positive sides, cover the plane and have disjoint interiors. -/
def IsTiling : Prop :=
  (∀ i, 1 ≤ side i) ∧ (⋃ i, tri (isUp i) (pos i) (side i)) = univ ∧
    ∀ i j, i ≠ j → Disjoint (interior (tri (isUp i) (pos i) (side i)))
      (interior (tri (isUp j) (pos j) (side j)))

variable {isUp pos side}

/-- The tiling in the form that the proof uses. -/
theorem IsTiling.tiling (h : IsTiling isUp pos side) : Repeats.IsTiling isUp pos side := by
  have e : ∀ b p n, tri b p n = Repeats.tri b p n := fun b p n => by cases b <;> rfl
  simp only [IsTiling, e] at h
  exact ⟨h.1, fun z => mem_iUnion.1 (h.2.1 ▸ mem_univ z), h.2.2⟩

/-- **Lemma 9.** If finitely many pairs of triangles share a side, then six triangles meet at
finitely many points only, and apart from finitely many triangles all sides lie in regular segments:
one triangle on one side of the segment and two on the other. -/
theorem lemma_nine (h : IsTiling isUp pos side)
    (few : {q : ι × ι | Shares isUp pos side q.1 q.2}.Finite) :
    {v | h.tiling.tiling.Six v}.Finite ∧
      {i | ∃ F, h.tiling.tiling.Flag i F ∧ ¬h.tiling.tiling.InRegular i F}.Finite := by
  sorry

end RepeatsCheck
