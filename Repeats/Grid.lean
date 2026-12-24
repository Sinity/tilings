module

public import Repeats.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Grid points in the triangles

The points of the grid of mesh `1 / 3` at a corner of a triangle that lie in its interior. The
interiors of the triangles of a tiling are disjoint, so different triangles have different grid
points. We count areas by counting grid points.
-/

@[expose] public section

namespace Repeats

/-- A point of the grid of mesh `1 / 3` at the frame `F`. -/
noncomputable def gridPt (F : Frame) (a b : ℕ) : ℝ × ℝ :=
  F.v + ((a + 1 : ℝ) / 3) • u F.d + ((b + 1 : ℝ) / 3) • u (F.d + sg F.c)

theorem inner_gridPt {F : Frame} {n a b : ℕ} (h : a + b + 3 ≤ 3 * n) :
    Inner F n (gridPt F a b) := by
  have h' : (a : ℝ) + b + 3 ≤ 3 * n := by exact_mod_cast h
  exact ⟨(a + 1) / 3, (b + 1) / 3, n - (a + 1) / 3 - (b + 1) / 3, by positivity, by positivity,
    by linarith, by ring, rfl⟩

theorem gridPt_injective (F : Frame) : Function.Injective fun q : ℕ × ℕ => gridPt F q.1 q.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  have e : gridPt F a b = gridPt F a' b' := e
  unfold gridPt at e
  rw [add_assoc, add_assoc] at e
  obtain ⟨h₁, h₂⟩ := coord_unique (add_left_cancel e)
  have ha : (a : ℝ) = a' := by linarith
  have hb : (b : ℝ) = b' := by linarith
  exact Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hb)

namespace Tiling
variable {ι : Type*} (T : Tiling ι) {i j : ι}

open Classical in
/-- The grid points in the triangle `i`. -/
noncomputable def gridPts (i : ι) : Finset (ℝ × ℝ) :=
  ((Finset.range (3 * T.side i) ×ˢ Finset.range (3 * T.side i)).filter
    fun q => q.1 + q.2 + 3 ≤ 3 * T.side i).image fun q => gridPt (T.base i) q.1 q.2

variable {T}

theorem gridPt_mem {a b : ℕ} (h : a + b + 3 ≤ 3 * T.side i) :
    gridPt (T.base i) a b ∈ T.gridPts i :=
  Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mk_mem_product
    (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)), h⟩, rfl⟩

theorem inner_of_mem_gridPts {g : ℝ × ℝ} (h : g ∈ T.gridPts i) :
    Inner (T.base i) (T.side i) g := by
  unfold gridPts at h
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
  exact inner_gridPt (Finset.mem_filter.1 hq).2

theorem gridPts_disjoint (hij : i ≠ j) : Disjoint (T.gridPts i) (T.gridPts j) :=
  Finset.disjoint_left.2 fun g hi hj =>
    hij (T.disj i j g (inner_of_mem_gridPts hi) (inner_of_mem_gridPts hj))

end Tiling
end Repeats
