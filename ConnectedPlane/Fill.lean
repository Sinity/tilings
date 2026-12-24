module

public import SquareTilings.Tools
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Regions filled by different squares

`Fills U x y R`: the squares with the sides in `U` fill the region `R` of unit cells. A region grows
by one rectangle at a time (`Fills.add`).
-/

@[expose] public section

namespace ConnectedPlane

open Finset SquareTilings

/-- The cell `(u, v)` lies in the `w × h` rectangle with lower left corner `(a, b)`. -/
def Box (a b w h : ℤ) (u v : ℤ) : Prop := a ≤ u ∧ u < a + w ∧ b ≤ v ∧ v < b + h

/-- The squares with the sides `n ∈ U` at `(x n, y n)` cover every cell of `R` exactly once and no
other cell. -/
structure Fills (U : Finset ℕ) (x y : ℕ → ℤ) (R : ℤ → ℤ → Prop) : Prop where
  pos : ∀ n ∈ U, 1 ≤ n
  sub : ∀ n ∈ U, ∀ u v, Box (x n) (y n) n n u v → R u v
  cover : ∀ u v, R u v → ∃ n ∈ U, Box (x n) (y n) n n u v
  unique : ∀ m ∈ U, ∀ n ∈ U, ∀ u v, Box (x m) (y m) m m u v → Box (x n) (y n) n n u v → m = n

variable {U S : Finset ℕ} {x y : ℕ → ℤ} {R R' : ℤ → ℤ → Prop}

lemma Fills.congr (h : Fills U x y R) (hR : ∀ u v, R u v ↔ R' u v) : Fills U x y R' := by
  obtain rfl : R = R' := funext fun u ↦ funext fun v ↦ propext (hR u v)
  exact h

/-- A tiled rectangle is put beside the region. The old squares stay where they are. -/
lemma Fills.add (h : Fills U x y R) {w l : ℕ} (hS : TilesRect w l S) (hd : Disjoint U S) (a b : ℤ)
    (hR : ∀ u v, Box a b w l u v → ¬ R u v) :
    ∃ x' y' : ℕ → ℤ, (∀ n ∈ U, x' n = x n ∧ y' n = y n) ∧
      Fills (U ∪ S) x' y' fun u v ↦ R u v ∨ Box a b w l u v := by
  classical
  obtain ⟨X, Y, hb, hc⟩ := hS
  have hSU : ∀ n ∈ S, n ∉ U := fun n hn hU ↦ disjoint_left.mp hd hU hn
  let x' : ℕ → ℤ := fun n ↦ if n ∈ U then x n else a + X n
  let y' : ℕ → ℤ := fun n ↦ if n ∈ U then y n else b + Y n
  have old : ∀ n ∈ U, x' n = x n ∧ y' n = y n := fun n hn ↦ by simp [x', y', hn]
  have new : ∀ n ∈ S, x' n = a + X n ∧ y' n = b + Y n := fun n hn ↦ by simp [x', y', hSU n hn]
  have hin : ∀ n ∈ S, ∀ u v, Box (x' n) (y' n) n n u v → Box a b w l u v := by
    intro n hn u v hu
    have := hb n hn
    rw [(new n hn).1, (new n hn).2] at hu
    unfold Box at hu ⊢
    omega
  have hcell : ∀ n ∈ S, ∀ u v, Box (x' n) (y' n) n n u v →
      Covers (X n) (Y n) n (u - a).toNat (v - b).toNat := by
    intro n hn u v hu
    rw [(new n hn).1, (new n hn).2] at hu
    unfold Box at hu
    unfold Covers
    omega
  have hold : ∀ n ∈ U, ∀ u v, Box (x' n) (y' n) n n u v → R u v := by
    intro n hn u v hu
    rw [(old n hn).1, (old n hn).2] at hu
    exact h.sub n hn u v hu
  refine ⟨x', y', old, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rcases mem_union.mp hn with hn | hn
    · exact h.pos n hn
    · exact (hb n hn).1
  · intro n hn u v hu
    rcases mem_union.mp hn with hn | hn
    · exact Or.inl (hold n hn u v hu)
    · exact Or.inr (hin n hn u v hu)
  · rintro u v (hu | hu)
    · obtain ⟨n, hn, hu⟩ := h.cover u v hu
      exact ⟨n, mem_union_left _ hn, by rwa [(old n hn).1, (old n hn).2]⟩
    · unfold Box at hu
      obtain ⟨n, ⟨hn, hcov⟩, -⟩ := hc (u - a).toNat (v - b).toNat (by omega) (by omega)
      refine ⟨n, mem_union_right _ hn, ?_⟩
      rw [(new n hn).1, (new n hn).2]
      unfold Covers at hcov
      unfold Box
      omega
  · intro m hm n hn u v hu hv
    rcases mem_union.mp hm with hm | hm <;> rcases mem_union.mp hn with hn | hn
    · rw [(old m hm).1, (old m hm).2] at hu
      rw [(old n hn).1, (old n hn).2] at hv
      exact h.unique m hm n hn u v hu hv
    · exact absurd (hold m hm u v hu) (hR u v (hin n hn u v hv))
    · exact absurd (hold n hn u v hv) (hR u v (hin m hm u v hu))
    · have hbox := hin m hm u v hu
      unfold Box at hbox
      exact (hc (u - a).toNat (v - b).toNat (by omega) (by omega)).unique
        ⟨hm, hcell m hm u v hu⟩ ⟨hn, hcell n hn u v hv⟩

/-- One square tiles itself. -/
lemma tilesRect_single {s : ℕ} (hs : 1 ≤ s) : TilesRect s s {s} := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, by simpa using hs, fun u v hu hv ↦ ⟨s, ?_, ?_⟩⟩
  · simp only [mem_singleton, Covers, true_and]
    omega
  · exact fun n hn ↦ mem_singleton.mp hn.1

/-- A new square is put beside the region. -/
lemma Fills.add_square (h : Fills U x y R) {s : ℕ} (hs : 1 ≤ s) (hU : s ∉ U) (a b : ℤ)
    (hR : ∀ u v, Box a b s s u v → ¬ R u v) :
    ∃ x' y' : ℕ → ℤ, (∀ n ∈ U, x' n = x n ∧ y' n = y n) ∧
      Fills (U ∪ {s}) x' y' fun u v ↦ R u v ∨ Box a b s s u v :=
  h.add (tilesRect_single hs) (disjoint_singleton_right.mpr hU) a b hR

end ConnectedPlane
