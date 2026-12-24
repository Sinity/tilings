module

public import Repeats.Places
public import Repeats.Grid
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Ring

/-!
# The lattice of the corners

The corners of a triangle differ by integer multiples of the unit vectors on the three lines, and
these have integer coordinates. So the corners of all flags of a half-plane lie in one lattice
(`HalfPlane.pt_sub_mem`), and so do the corners of the frames `T.base` of their triangles
(`base_sub_pt_mem`). The grid points in these triangles lie in the lattice of mesh `1 / 3`
(`HalfPlane.three_smul_sub_mem`).
-/

@[expose] public section

namespace Repeats
namespace Tiling
open Flags
variable {ι : Type*} {T : Tiling ι}

/-- The lattice of the points with integer coordinates. -/
def lattice : AddSubgroup (ℝ × ℝ) where
  carrier := {v | ∃ m n : ℤ, v = ((m : ℝ), (n : ℝ))}
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by simp⟩
  zero_mem' := ⟨0, 0, Prod.ext (by simp) (by simp)⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by simp⟩

theorem mem_lattice_iff {v : ℝ × ℝ} : v ∈ lattice ↔ ∃ m n : ℤ, v = ((m : ℝ), (n : ℝ)) := Iff.rfl

/-- It contains the unit vectors on the three lines. -/
theorem smul_w_mem (a : ℤ) (l : ZMod 3) : (a : ℝ) • w l ∈ lattice := by
  refine mem_lattice_iff.2 ⟨a * (![1, 0, -1] : ZMod 3 → ℤ) l, a * (![0, -1, 1] : ZMod 3 → ℤ) l, ?_⟩
  rw [w_eq]
  ext <;> simp

theorem three_smul_mem {v : ℝ × ℝ} (h : v ∈ lattice) : (3 : ℝ) • v ∈ lattice := by
  have h₃ := lattice.nsmul_mem h 3
  rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at h₃

theorem u_mem (d : ZMod 6) : u d ∈ lattice := by
  rw [u_eq_smul_w]
  exact smul_w_mem _ _

theorem three_smul_gridPt_sub_mem (F : Frame) (a b : ℕ) :
    (3 : ℝ) • (gridPt F a b - F.v) ∈ lattice := by
  have e : (3 : ℝ) • (gridPt F a b - F.v) =
      (a + 1 : ℝ) • u F.d + (b + 1 : ℝ) • u (F.d + sg F.c) := by
    unfold gridPt
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul]
      ring
  have m : ∀ (n : ℕ) (d : ZMod 6), (n + 1 : ℝ) • u d ∈ lattice := fun n d => by
    have h := lattice.nsmul_mem (u_mem d) (n + 1)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one] at h
  rw [e]
  exact lattice.add_mem (m a _) (m b _)

theorem pt_s_sub_mem (F : T.Flags) : (T.s F).pt - F.pt ∈ lattice := by
  rw [pt_s, add_sub_cancel_left]
  exact smul_w_mem _ _

/-- The corner of the frame `T.base` of a triangle lies in the lattice at the corner of any of its
flags. -/
theorem base_sub_pt_mem (F : T.Flags) : (T.base F.tile).v - F.pt ∈ lattice := by
  have s₂ : (T.s (T.s F)).pt - F.pt ∈ lattice := by
    have h := lattice.add_mem (pt_s_sub_mem (T.s F)) (pt_s_sub_mem F)
    rwa [sub_add_sub_cancel] at h
  have e₂ : ((F.1.turn (T.side F.tile)).turn (T.side F.tile)).v = (T.s (T.s F)).pt := by
    have e : (T.s (T.s F)).pt =
        ((F.1.turn (T.side F.tile)).turn (T.side (T.s F).tile)).v := rfl
    rw [e, tile_s]
  have h := mem_flags_symm F.flag_tile
  simp only [flags, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h | h | h <;> rw [h]
  · change F.pt - F.pt ∈ lattice
    rw [sub_self]
    exact lattice.zero_mem
  · exact pt_s_sub_mem F
  · rw [e₂]
    exact s₂
  · change F.pt - F.pt ∈ lattice
    rw [sub_self]
    exact lattice.zero_mem
  · exact pt_s_sub_mem F
  · change ((F.1.turn (T.side F.tile)).turn (T.side F.tile)).v - F.pt ∈ lattice
    rw [e₂]
    exact s₂

namespace HalfPlane
variable (H : T.HalfPlane)

theorem pt_right_sub_mem (x y : ℤ) : (H.pos (x + 1) y).pt - (H.pos x y).pt ∈ lattice := by
  rw [H.pt_right, add_sub_cancel_left]
  exact smul_w_mem _ _

theorem pt_up_sub_mem {y : ℤ} (hy : 1 ≤ H.depth y) (x : ℤ) :
    (H.pos x (y + 1)).pt - (H.pos x y).pt ∈ lattice := by
  rw [H.pt_up hy, sub_sub_cancel_left]
  exact lattice.neg_mem (smul_w_mem _ _)

theorem pt_row_sub_mem (x y : ℤ) : (H.pos x y).pt - (H.pos 0 y).pt ∈ lattice := by
  induction x using Int.induction_on with
  | zero =>
    rw [sub_self]
    exact lattice.zero_mem
  | succ i ih =>
    have h := lattice.add_mem (H.pt_right_sub_mem i y) ih
    rwa [sub_add_sub_cancel] at h
  | pred i ih =>
    have e := H.pt_right_sub_mem (-(i : ℤ) - 1) y
    rw [sub_add_cancel] at e
    have h := lattice.sub_mem ih e
    rwa [sub_sub_sub_cancel_left] at h

theorem pt_col_sub_mem (n : ℕ) : ∀ y : ℤ, 1 ≤ H.depth y → 1 ≤ H.depth (y + n) →
    (H.pos 0 (y + n)).pt - (H.pos 0 y).pt ∈ lattice := by
  induction n with
  | zero =>
    intro y _ _
    rw [Nat.cast_zero, add_zero, sub_self]
    exact lattice.zero_mem
  | succ n ih =>
    intro y hy hy'
    have hn : 1 ≤ H.depth (y + n) := H.depth_between hy hy' (by omega) (by omega)
    have h := lattice.add_mem (H.pt_up_sub_mem hn 0) (ih y hy hn)
    rw [sub_add_sub_cancel] at h
    rwa [show y + ((n + 1 : ℕ) : ℤ) = y + n + 1 by push_cast; ring]

/-- **The corners of all flags of a half-plane lie in one lattice.** -/
theorem pt_sub_mem {x x' y y' : ℤ} (hy : 1 ≤ H.depth y) (hy' : 1 ≤ H.depth y') :
    (H.pos x y).pt - (H.pos x' y').pt ∈ lattice := by
  have col : (H.pos 0 y).pt - (H.pos 0 y').pt ∈ lattice := by
    rcases le_total y' y with h | h
    · obtain ⟨n, rfl⟩ := Int.le.dest h
      exact H.pt_col_sub_mem n y' hy' hy
    · obtain ⟨n, rfl⟩ := Int.le.dest h
      have h := lattice.neg_mem (H.pt_col_sub_mem n y hy hy')
      rwa [neg_sub] at h
  have h := lattice.sub_mem (lattice.add_mem (H.pt_row_sub_mem x y) col) (H.pt_row_sub_mem x' y')
  rwa [sub_add_sub_cancel, sub_sub_sub_cancel_right] at h

/-- **The grid points in the triangles of a half-plane lie in one lattice of mesh `1 / 3`.** -/
theorem three_smul_sub_mem {x y x₀ y₀ : ℤ} (hy : 1 ≤ H.depth y) (hy₀ : 1 ≤ H.depth y₀)
    {g : ℝ × ℝ} (hg : g ∈ T.gridPts (H.pos x y).tile) :
    (3 : ℝ) • (g - (H.pos x₀ y₀).pt) ∈ lattice := by
  unfold gridPts at hg
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hg
  have h₁ := three_smul_gridPt_sub_mem (T.base (H.pos x y).tile) q.1 q.2
  have h₂ := three_smul_mem (lattice.add_mem (base_sub_pt_mem (H.pos x y))
    (H.pt_sub_mem (x := x) (x' := x₀) hy hy₀))
  have h := lattice.add_mem h₁ h₂
  rwa [sub_add_sub_cancel, ← smul_add, sub_add_sub_cancel] at h

end HalfPlane
end Tiling
end Repeats
