module

public import ConnectedSquares.Reduction
public import ConnectedSquares.Pieces

/-!
# The squares `1, …, n` cannot all be connected

In every tiling of the plane by different squares that contains the sides `1, …, 19`, the squares
`1, …, n` are disconnected for some `n ≤ 19`. The proof combines the reduction to integer positions
with the certificates in `ConnectedSquares.Pieces`.
-/

@[expose] public section

namespace ConnectedSquares
open Set

variable {S : Set ℕ} {x y : ℕ → ℝ}

/-- **Main theorem.** In every tiling of the plane by squares with different integer sides that
contains the sides `1, …, 19` there is an `n ≤ 19` for which the squares `1, …, n` are not
connected, even if touching at a corner counts. -/
theorem IsTiling.exists_not_connected (h : IsTiling S x y) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬ConnectedBy (Touch x y) n := by
  by_contra! H
  obtain ⟨T, hX, hY⟩ := h.exists_tiling hS H
  exact false_of_refuted (by norm_num) refuted_start_512 refuted_start_513 T hX hY

theorem ShareSegment.touch {a b : ℕ} (h : ShareSegment x y a b) : Touch x y a b := by
  obtain ⟨p, q, -, h⟩ := h
  exact ⟨p, h (left_mem_segment ℝ p q)⟩

theorem ConnectedBy.mono {r r' : ℕ → ℕ → Prop} (hr : ∀ a b, r a b → r' a b) {n : ℕ}
    (h : ConnectedBy r n) : ConnectedBy r' n := fun i hi j hj =>
  (h i hi j hj).lift id fun a b hab => ⟨hab.1, hab.2.1, hr a b hab.2.2⟩

/-- The same for contact along a segment of positive length. -/
theorem IsTiling.exists_not_connected_by_segments (h : IsTiling S x y)
    (hS : ∀ n ∈ Icc 1 19, n ∈ S) : ∃ n ∈ Icc 1 19, ¬ConnectedBy (ShareSegment x y) n := by
  obtain ⟨n, hn, H⟩ := h.exists_not_connected hS
  exact ⟨n, hn, fun h => H (h.mono fun _ _ => ShareSegment.touch)⟩

/-- If the union of the closed squares `1, …, n` is a connected set, then the squares are connected
by contact. -/
theorem connectedBy_of_isPreconnected {n : ℕ}
    (h : IsPreconnected (⋃ i ∈ Icc 1 n, square x y i)) : ConnectedBy (Touch x y) n := by
  intro i hi j hj
  by_contra hij
  let r := fun a b => a ∈ Icc 1 n ∧ b ∈ Icc 1 n ∧ Touch x y a b
  let C := {a ∈ Icc 1 n | Relation.ReflTransGen r i a}
  let D := {a ∈ Icc 1 n | ¬Relation.ReflTransGen r i a}
  have closed : ∀ A ⊆ Icc 1 n, IsClosed (⋃ a ∈ A, square x y a) := fun A hA =>
    ((finite_Icc 1 n).subset hA).isClosed_biUnion fun a _ => isClosed_Icc.prod isClosed_Icc
  have corner : ∀ a, (x a, y a) ∈ square x y a := fun a => by simp [square]
  have point : ∀ A : Set ℕ, A ⊆ Icc 1 n → ∀ a ∈ A,
      ((⋃ i ∈ Icc 1 n, square x y i) ∩ ⋃ a ∈ A, square x y a).Nonempty := fun A hA a ha =>
    ⟨_, mem_biUnion (hA ha) (corner a), mem_biUnion ha (corner a)⟩
  obtain ⟨p, -, hpC, hpD⟩ := isPreconnected_closed_iff.1 h _ _
    (closed C (sep_subset _ _)) (closed D (sep_subset _ _))
    (by
      intro p hp
      obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hp
      by_cases hr : Relation.ReflTransGen r i a
      · exact .inl (mem_biUnion (show a ∈ C from ⟨ha, hr⟩) hpa)
      · exact .inr (mem_biUnion (show a ∈ D from ⟨ha, hr⟩) hpa))
    (point C (sep_subset _ _) i ⟨hi, .refl⟩) (point D (sep_subset _ _) j ⟨hj, hij⟩)
  obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hpC
  obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.1 hpD
  exact hb.2 (ha.2.tail ⟨ha.1, hb.1, p, hpa, hpb⟩)

/-- The same for the union as a subset of the plane: for some `n ≤ 19`, the union of the closed
squares `1, …, n` is not connected. -/
theorem IsTiling.exists_not_isConnected (h : IsTiling S x y) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬IsConnected (⋃ i ∈ Icc 1 n, square x y i) := by
  obtain ⟨n, hn, H⟩ := h.exists_not_connected hS
  exact ⟨n, hn, fun h => H (connectedBy_of_isPreconnected h.isPreconnected)⟩

end ConnectedSquares
