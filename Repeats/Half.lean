module

public import Repeats.Orbits
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The half-plane: coordinates

The flags of a half-plane get coordinates in `ℤ × ℤ` such that `P` adds one to `x` and `Q` adds one
to `y`: `H.pos x y`. The half-plane consists of the rows `y` with `0 ≤ H.depth y`, and the depth
is `y` or `-y`. Every triangle has at most three flags in the half-plane.
-/

@[expose] public section

namespace Repeats
namespace Tiling
open Flags
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

theorem line_Q {F : T.Flags} (h : T.Clean F) : (T.Q F).line = F.line + 2 := by
  rw [Q_apply h, line_t, show T.r F = T.s (T.s (T.t F)) from rfl, line_s, line_s, line_t]
  exact (by decide +kernel : ∀ l : ZMod 3, l + 2 + 2 + 2 + 2 = l + 2) _

namespace HalfPlane

/-- The flag in the column `x` of the row number `y`. -/
noncomputable def flag (x : ℤ) (y : ℕ) : T.Flags := (T.P ^ x) ((H.R ^ y) H.z)

theorem flag_injective {x x' : ℤ} {y y' : ℕ} (e : H.flag x y = H.flag x' y') : x = x' ∧ y = y' :=
  (H.inj y y' x x' e).symm

theorem R_flag (x : ℤ) (y : ℕ) : H.R (H.flag x y) = H.flag x (y + 1) := by
  rw [flag, orbit_step (C := T.Clean) (comm_dir H.dir) (fun m => H.clean y m), flag, pow_succ',
    Equiv.Perm.mul_apply]

open Classical in
/-- The number of the row `y`, if the rows are counted so that `Q` adds one to `y`. -/
noncomputable def depth (y : ℤ) : ℤ := if H.R = T.Q then y else -y

theorem le_depth {y b : ℤ} {n : ℕ} (h : |b - y| ≤ n) : H.depth y - n ≤ H.depth b := by
  rw [abs_le] at h
  unfold depth
  split_ifs <;> omega

theorem depth_between {u v y n : ℤ} (hu : n ≤ H.depth u) (hv : n ≤ H.depth v) (h : min u v ≤ y)
    (h' : y ≤ max u v) : n ≤ H.depth y := by
  unfold depth at hu hv ⊢
  split_ifs at hu hv ⊢ <;> omega

theorem depth_depth (y : ℤ) : H.depth (H.depth y) = y := by
  unfold depth
  split_ifs <;> omega

/-- The flag at `(x, y)`. -/
noncomputable def pos (x y : ℤ) : T.Flags := H.flag x (H.depth y).toNat

theorem clean_pos (x y : ℤ) : T.Clean (H.pos x y) := H.clean _ _

theorem pos_injective {x x' y y' : ℤ} (hy : 0 ≤ H.depth y) (hy' : 0 ≤ H.depth y')
    (e : H.pos x y = H.pos x' y') : x = x' ∧ y = y' := by
  obtain ⟨h₁, h₂⟩ := H.flag_injective e
  refine ⟨h₁, ?_⟩
  unfold depth at hy hy' h₂
  split_ifs at hy hy' h₂ <;> omega

theorem P_pos (x y : ℤ) : T.P (H.pos x y) = H.pos (x + 1) y := by
  rw [pos, pos, flag, flag, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

theorem P_inv_pos (x y : ℤ) : T.P⁻¹ (H.pos x y) = H.pos (x - 1) y := by
  rw [Equiv.Perm.inv_eq_iff_eq, P_pos, sub_add_cancel]

theorem Q_pos {y : ℤ} (hy : 1 ≤ H.depth y) (x : ℤ) : T.Q (H.pos x y) = H.pos x (y + 1) := by
  unfold pos
  unfold depth at hy ⊢
  split_ifs at hy ⊢ with h
  · rw [show (y + 1).toNat = y.toNat + 1 by omega, ← R_flag, h]
  · obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, (-(y + 1)).toNat = n ∧ (-y).toNat = n + 1 := ⟨_, rfl, by omega⟩
    rw [hn, hn', ← R_flag, H.dir.resolve_left h, ← Equiv.Perm.mul_apply, mul_inv_cancel,
      Equiv.Perm.one_apply]

theorem Q_inv_pos {y : ℤ} (hy : 1 ≤ H.depth (y - 1)) (x : ℤ) :
    T.Q⁻¹ (H.pos x y) = H.pos x (y - 1) := by
  rw [Equiv.Perm.inv_eq_iff_eq, H.Q_pos hy, sub_add_cancel]

/-- The places of the half-plane with a triangle of side `n`. -/
def places (n : ℕ) : Set (ℤ × ℤ) := {q | 0 ≤ H.depth q.2 ∧ T.side (H.pos q.1 q.2).tile = n}

/-- Every side occurs in the half-plane at most three times as often as in the tiling. -/
theorem ncard_places_le {n : ℕ} (fin : {i | T.side i = n}.Finite) :
    (H.places n).Finite ∧ (H.places n).ncard ≤ 3 * {i | T.side i = n}.ncard := by
  classical
  have three : ∀ i, ∃ S : Finset T.Flags, S.card ≤ 3 ∧ ∀ F : T.Flags, F.tile = i → F ∈ S := by
    intro i
    obtain ⟨F, rfl⟩ := T.exists_flags i
    refine ⟨{F, T.s F, T.s (T.s F)}, Finset.card_le_three, fun G hG => ?_⟩
    rcases eq_of_tile_eq hG.symm with e | e | e <;> simp [e]
  choose S hS hmem using three
  have maps : Set.MapsTo (fun q : ℤ × ℤ => H.pos q.1 q.2) (H.places n)
      (fin.toFinset.biUnion S : Finset T.Flags) :=
    fun q hq => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, fin.mem_toFinset.2 hq.2, hmem _ _ rfl⟩)
  have inj : Set.InjOn (fun q : ℤ × ℤ => H.pos q.1 q.2) (H.places n) := fun q hq q' hq' e =>
    Prod.ext (H.pos_injective hq.1 hq'.1 e).1 (H.pos_injective hq.1 hq'.1 e).2
  refine ⟨Set.Finite.of_injOn maps inj (Finset.finite_toSet _), ?_⟩
  calc (H.places n).ncard
      ≤ ((fin.toFinset.biUnion S : Finset T.Flags) : Set T.Flags).ncard :=
        Set.ncard_le_ncard_of_injOn _ maps inj (Finset.finite_toSet _)
    _ = (fin.toFinset.biUnion S).card := Set.ncard_coe_finset _
    _ ≤ fin.toFinset.card * 3 := Finset.card_biUnion_le_card_mul _ _ _ fun i _ => hS i
    _ = 3 * {i | T.side i = n}.ncard := by rw [Set.ncard_eq_toFinset_card _ fin, mul_comm]

end HalfPlane
end Tiling
end Repeats
