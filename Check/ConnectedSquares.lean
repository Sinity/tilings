module

public import ConnectedPlane.Start
public import ConnectedSquares
public import ParallelSides.Squares

/-!
# Connected prefixes: the verified statements

The theorems are written out here, so that no definition from the proof has to be trusted.
In `ConnectedPrefixes` all squares have sides parallel to the axes; in `TiltedPrefixes` they may be
turned by any angles.
Squares are named by their sides, so no side occurs twice. Positions are real numbers.
-/

@[expose] public section

namespace ConnectedPrefixes
open Set

/-- The closed square of side `n` with lower left corner `(x n, y n)`. -/
def square (x y : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) := Icc (x n) (x n + n) ×ˢ Icc (y n) (y n + n)

/-- One square of each side `n ∈ S` tile the plane: the closed squares cover it, and their
interiors are disjoint. -/
def Tiles (S : Set ℕ) (x y : ℕ → ℝ) : Prop :=
  (∀ n ∈ S, 0 < n) ∧ ⋃ n ∈ S, square x y n = univ ∧
    ∀ m ∈ S, ∀ n ∈ S, m ≠ n → Disjoint (interior (square x y m)) (interior (square x y n))

/-- Any two of the squares `1, …, n` are joined by a chain of squares from `1, …, n` in which
consecutive squares are in relation `r`. -/
def Connected (r : ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
    Relation.ReflTransGen (fun a b => a ∈ Icc 1 n ∧ b ∈ Icc 1 n ∧ r a b) i j

variable {S : Set ℕ} {x y : ℕ → ℝ}

theorem Tiles.isTiling (h : Tiles S x y) : ConnectedSquares.IsTiling S x y :=
  ⟨h.1, h.2.1, fun m hm n hn hmn => h.2.2 m hm n hn hmn⟩

/-- **Main theorem.** If the sides `1, …, 19` occur in a tiling of the plane by different squares,
then the squares `1, …, n` are disconnected for some `n ≤ 19`. Here two squares are in contact if
they have a common point; a common corner is enough. -/
theorem not_connected (h : Tiles S x y) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬Connected (fun a b => (square x y a ∩ square x y b).Nonempty) n :=
  h.isTiling.exists_not_connected hS

/-- The same if contact means a common segment of positive length. -/
theorem not_connected_by_segments (h : Tiles S x y) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬Connected
      (fun a b => ∃ p q : ℝ × ℝ, p ≠ q ∧ segment ℝ p q ⊆ square x y a ∩ square x y b) n :=
  h.isTiling.exists_not_connected_by_segments hS

/-- The same in terms of topology: for some `n ≤ 19` the union of the closed squares `1, …, n` is
not a connected set. -/
theorem union_not_connected (h : Tiles S x y) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬IsConnected (⋃ i ∈ Icc 1 n, square x y i) :=
  h.isTiling.exists_not_isConnected hS

/-- **Eighteen squares stay together.** There is a tiling of the plane with exactly one square of
each side `1, 2, 3, …` in which, for every `n ≤ 18`, the squares `1, …, n` are connected along
segments of positive length. All corners have integer coordinates. -/
theorem eighteen_connected : ∃ x y : ℕ → ℤ,
    Tiles {n | 1 ≤ n} (fun n ↦ x n) (fun n ↦ y n) ∧
    ∀ n ≤ 18, Connected (fun a b ↦ ∃ p q : ℝ × ℝ, p ≠ q ∧ segment ℝ p q ⊆
      square (fun n ↦ x n) (fun n ↦ y n) a ∩ square (fun n ↦ x n) (fun n ↦ y n) b) n := by
  obtain ⟨x, y, h, hc⟩ := ConnectedPlane.exists_tiling
  exact ⟨x, y, ⟨h.pos, h.cover, fun m hm n hn hmn ↦ h.disjoint hm hn hmn⟩, hc⟩

end ConnectedPrefixes

/-! ### Squares in any position -/

namespace TiltedPrefixes
open Set
open ConnectedPrefixes (Connected)

/-- The closed square of side `n` with one corner at `(x n, y n)`, turned about this corner by the
angle `θ n`. -/
def square (x y θ : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ s ∈ Icc (0 : ℝ) n, ∃ t ∈ Icc (0 : ℝ) n,
    p = (x n + s * Real.cos (θ n) - t * Real.sin (θ n),
      y n + s * Real.sin (θ n) + t * Real.cos (θ n))}

/-- One square of each side `n ∈ S` tile the plane: the closed squares cover it, and their
interiors are disjoint. -/
def Tiles (S : Set ℕ) (x y θ : ℕ → ℝ) : Prop :=
  (∀ n ∈ S, 0 < n) ∧ ⋃ n ∈ S, square x y θ n = univ ∧
    ∀ m ∈ S, ∀ n ∈ S, m ≠ n → Disjoint (interior (square x y θ m)) (interior (square x y θ n))

variable {S : Set ℕ} {x y θ : ℕ → ℝ}

/-- **Parallel sides.** In a tiling of the plane by squares with different positive integer sides,
turned by any angles, any two angles differ by a multiple of a quarter turn. -/
theorem parallel_sides (h : Tiles S x y θ) : ∀ m ∈ S, ∀ n ∈ S,
    ∃ k : ℤ, θ m - θ n = k * (Real.pi / 2) := by
  intro m hm n hn
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (TiltedSquares.Tiles.parallel h hm hn)
  exact ⟨k, by linarith⟩

/-- **Main theorem.** If the sides `1, …, 19` occur in a tiling of the plane by different squares in
any position, then the squares `1, …, n` are disconnected for some `n ≤ 19`. Here two squares are in
contact if they have a common point; a common corner is enough. -/
theorem not_connected (h : Tiles S x y θ) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬Connected (fun a b => (square x y θ a ∩ square x y θ b).Nonempty) n := by
  obtain ⟨e, x', y', h', he⟩ := TiltedSquares.Tiles.exists_isTiling h ⟨1, hS 1 (by simp)⟩
  obtain ⟨n, hn, H⟩ := h'.exists_not_connected hS
  refine ⟨n, hn, fun hc => H fun i hi j hj => ?_⟩
  have mem : ∀ a ∈ Icc 1 n, a ∈ S := fun a ha => hS a ⟨ha.1, ha.2.trans hn.2⟩
  refine (hc i hi j hj).lift id fun a b hab => ⟨hab.1, hab.2.1, ?_⟩
  change (ConnectedSquares.square x' y' a ∩ ConnectedSquares.square x' y' b).Nonempty
  rw [← he a (mem a hab.1), ← he b (mem b hab.2.1), ← image_inter e.injective]
  exact hab.2.2.image e

/-- The same if contact means a common segment of positive length. -/
theorem not_connected_by_segments (h : Tiles S x y θ) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬Connected
      (fun a b => ∃ p q : ℝ × ℝ, p ≠ q ∧ segment ℝ p q ⊆ square x y θ a ∩ square x y θ b) n := by
  obtain ⟨n, hn, H⟩ := not_connected h hS
  refine ⟨n, hn, fun hc => H fun i hi j hj => (hc i hi j hj).lift id ?_⟩
  rintro a b ⟨ha, hb, p, q, -, hpq⟩
  exact ⟨ha, hb, p, hpq (left_mem_segment ℝ p q)⟩

/-- The same in terms of topology: for some `n ≤ 19` the union of the closed squares `1, …, n` is
not a connected set. -/
theorem union_not_connected (h : Tiles S x y θ) (hS : ∀ n ∈ Icc 1 19, n ∈ S) :
    ∃ n ∈ Icc 1 19, ¬IsConnected (⋃ i ∈ Icc 1 n, square x y θ i) := by
  obtain ⟨e, x', y', h', he⟩ := TiltedSquares.Tiles.exists_isTiling h ⟨1, hS 1 (by simp)⟩
  obtain ⟨n, hn, H⟩ := h'.exists_not_isConnected hS
  refine ⟨n, hn, fun hc => H ?_⟩
  have := hc.image e e.continuous.continuousOn
  rw [image_iUnion₂] at this
  have hu : ⋃ i ∈ Icc 1 n, e '' square x y θ i =
      ⋃ i ∈ Icc 1 n, ConnectedSquares.square x' y' i :=
    iUnion₂_congr fun i hi => he i (hS i ⟨hi.1, hi.2.trans hn.2⟩)
  rwa [hu] at this

end TiltedPrefixes

#print axioms ConnectedPrefixes.not_connected
#print axioms ConnectedPrefixes.not_connected_by_segments
#print axioms ConnectedPrefixes.union_not_connected
#print axioms ConnectedPrefixes.eighteen_connected
#print axioms TiltedPrefixes.parallel_sides
#print axioms TiltedPrefixes.not_connected
#print axioms TiltedPrefixes.not_connected_by_segments
#print axioms TiltedPrefixes.union_not_connected
