module

public import ConnectedPlane.Plane
public import ConnectedSquares.Example
public import ConnectedSquares.Statement
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum.Basic

/-!
# From the list to the plane

The 94 squares of the list `core` fill a rectangle without three corner pieces (`fills_core`). By the
previous files they extend to a tiling of the plane with one square of each side, in which
`1, …, n` are connected for each `n ≤ 18` (`exists_tiling`).
-/

@[expose] public section

namespace ConnectedPlane

open Finset ConnectedSquares

/-- The horizontal position of the square of side `n` in the list `core`. -/
def coreX (n : ℕ) : ℤ := ((core.lookup n).getD (0, 0)).1

/-- The vertical position of the square of side `n` in the list `core`. -/
def coreY (n : ℕ) : ℤ := ((core.lookup n).getD (0, 0)).2

/-- The sides in the list `core`. -/
def coreU : Finset ℕ := (core.map (·.1)).toFinset

lemma core_pos : ∀ q ∈ core, 1 ≤ q.1 ∧ coreX q.1 = q.2.1 ∧ coreY q.1 = q.2.2 := by
  decide +kernel

lemma exists_mem_core {n : ℕ} (hn : n ∈ coreU) : (n, coreX n, coreY n) ∈ core := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  rw [(core_pos q hq).2.1, (core_pos q hq).2.2]
  exact hq

lemma mem_coreU {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 18) : n ∈ coreU :=
  List.mem_toFinset.mpr (core_sides.2 n (by rw [List.mem_range'_1]; omega))

/-- Disjoint squares in a finite region fill it if they have its area. -/
lemma fills_of_card {U : Finset ℕ} {x y : ℕ → ℤ} {R : ℤ → ℤ → Prop} (F : Finset (ℤ × ℤ))
    (mem_F : ∀ c, c ∈ F ↔ R c.1 c.2) (pos : ∀ n ∈ U, 1 ≤ n)
    (sub : ∀ n ∈ U, ∀ u v, Box (x n) (y n) n n u v → R u v)
    (unique : ∀ m ∈ U, ∀ n ∈ U, ∀ u v,
      Box (x m) (y m) m m u v → Box (x n) (y n) n n u v → m = n)
    (area : ∑ n ∈ U, n * n = #F) : Fills U x y R := by
  let cells (n : ℕ) : Finset (ℤ × ℤ) := Ico (x n) (x n + n) ×ˢ Ico (y n) (y n + n)
  have mem_cells : ∀ n c, c ∈ cells n ↔ Box (x n) (y n) n n c.1 c.2 := fun n c ↦ by
    simp only [cells, mem_product, mem_Ico, Box, and_assoc]
  have hcells : ∀ n, #(cells n) = n * n := fun n ↦ by
    rw [card_product, Int.card_Ico, Int.card_Ico]
    congr 1 <;> omega
  have hunion : #(U.biUnion cells) = ∑ n ∈ U, n * n := by
    rw [card_biUnion fun m hm n hn hmn ↦ disjoint_left.mpr fun c hc hc' ↦
      hmn (unique m hm n hn _ _ ((mem_cells _ _).mp hc) ((mem_cells _ _).mp hc'))]
    exact sum_congr rfl fun n _ ↦ hcells n
  have heq : U.biUnion cells = F := by
    refine eq_of_subset_of_card_le (fun c hc ↦ ?_) (by rw [hunion, area])
    obtain ⟨n, hn, hc⟩ := mem_biUnion.mp hc
    exact (mem_F c).mpr (sub n hn _ _ ((mem_cells _ _).mp hc))
  refine ⟨pos, sub, fun u v h ↦ ?_, unique⟩
  obtain ⟨n, hn, hc⟩ := mem_biUnion.mp (heq ▸ (mem_F (u, v)).mpr h)
  exact ⟨n, hn, (mem_cells _ _).mp hc⟩

/-- The rectangle `[a, a') × [b, b')`. -/
def rect (a a' b b' : ℤ) : Finset (ℤ × ℤ) := Ico a a' ×ˢ Ico b b'

/-- The cells of the first region. -/
def cells₀ : Finset (ℤ × ℤ) :=
  rect (-5184) 1585 (-404) 3434 \ (rect (-5184) (-692) (-404) (-89) ∪
    (rect (-33) 1585 (-404) (-351) ∪ (rect 329 1585 (-351) (-156) ∪ rect 566 1585 1591 3434)))

lemma region_zero : region 0 = Region (-5184) 1585 (-404) 3434 (-692) (-351) 329 1591 := by
  simp [region, side, side₀, side₁]

lemma mem_cells₀ (c : ℤ × ℤ) : c ∈ cells₀ ↔ region 0 c.1 c.2 := by
  rw [region_zero]
  simp only [cells₀, rect, mem_sdiff, mem_union, mem_product, mem_Ico, Region]
  omega

lemma card_cells₀ :
    #cells₀ = 6769 * 3838 - (4492 * 315 + (1618 * 53 + (1256 * 195 + 1019 * 1843))) := by
  rw [cells₀, card_sdiff_of_subset, card_union_of_disjoint, card_union_of_disjoint,
    card_union_of_disjoint]
  · simp [rect]
  · simp only [disjoint_left, rect, mem_product, mem_Ico]
    omega
  · simp only [disjoint_left, rect, mem_union, mem_product, mem_Ico]
    omega
  · simp only [disjoint_left, rect, mem_union, mem_product, mem_Ico]
    omega
  · intro c
    simp only [rect, mem_union, mem_product, mem_Ico]
    omega

/-- The 94 squares fill the first region. -/
theorem fills_core : Fills coreU coreX coreY (region 0) := by
  refine fills_of_card cells₀ mem_cells₀ (fun n hn ↦ (core_pos _ (exists_mem_core hn)).1)
    (fun n hn u v hu ↦ ?_) (fun m hm n hn u v hu hv ↦ ?_) ?_
  · have := core_mem _ (exists_mem_core hn)
    rw [region_zero]
    unfold Box at hu
    unfold Region
    dsimp only at this
    omega
  · by_contra hmn
    have := core_apart _ (exists_mem_core hm) _ (exists_mem_core hn) hmn
    unfold Box at hu hv
    dsimp only at this
    omega
  · rw [coreU, List.sum_toFinset _ core_sides.1, List.map_map, card_cells₀]
    exact core_area

/-- A tiling of the unit cells is a tiling of the plane by closed squares. -/
lemma isTiling_of_cells {x y : ℕ → ℤ}
    (h : ∀ u v, ∃! n : ℕ, 1 ≤ n ∧ Box (x n) (y n) n n u v) :
    IsTiling {n | 1 ≤ n} (fun n ↦ x n) (fun n ↦ y n) := by
  refine ⟨fun n hn ↦ hn, Set.eq_univ_of_forall fun c ↦ ?_, fun m hm n hn hmn ↦ ?_⟩
  · obtain ⟨n, ⟨hn, h1, h2, h3, h4⟩, -⟩ := h ⌊c.1⌋ ⌊c.2⌋
    refine Set.mem_biUnion (x := n) hn ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact Int.le_floor.mp h1
    · have := (Int.floor_lt.mp h2).le
      push_cast at this
      exact this
    · exact Int.le_floor.mp h3
    · have := (Int.floor_lt.mp h4).le
      push_cast at this
      exact this
  · refine Set.disjoint_left.mpr fun c hc hc' ↦ hmn ?_
    have key : ∀ k : ℕ, c ∈ interior (square (fun n ↦ x n) (fun n ↦ y n) k) →
        Box (x k) (y k) k k ⌊c.1⌋ ⌊c.2⌋ := by
      intro k hk
      rw [square, interior_prod_eq, interior_Icc, interior_Icc] at hk
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
      exact ⟨Int.le_floor.mpr h1.le, Int.floor_lt.mpr (by exact_mod_cast h2),
        Int.le_floor.mpr h3.le, Int.floor_lt.mpr (by exact_mod_cast h4)⟩
    exact (h ⌊c.1⌋ ⌊c.2⌋).unique ⟨hm, key m hc⟩ ⟨hn, key n hc'⟩

/-- Two squares side by side share a segment. -/
lemma shareSegment_of_le {x y : ℕ → ℝ} {a b : ℕ}
    (h : (x a + a = x b ∨ x b + b = x a) ∧ max (y a) (y b) < min (y a + a) (y b + b) ∨
      (y a + a = y b ∨ y b + b = y a) ∧ max (x a) (x b) < min (x a + a) (x b + b)) :
    ShareSegment x y a b := by
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hb : (0 : ℝ) ≤ b := b.cast_nonneg
  have convex : Convex ℝ (square x y a ∩ square x y b) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).inter ((convex_Icc _ _).prod (convex_Icc _ _))
  rcases h with ⟨h, hlt⟩ | ⟨h, hlt⟩
  · obtain ⟨s, h₁, h₂, h₃, h₄⟩ : ∃ s, x a ≤ s ∧ s ≤ x a + a ∧ x b ≤ s ∧ s ≤ x b + b := by
      rcases h with h | h
      · exact ⟨x b, by linarith, by linarith, le_rfl, by linarith⟩
      · exact ⟨x a, le_rfl, by linarith, by linarith, by linarith⟩
    obtain ⟨h₅, h₆⟩ := lt_min_iff.mp hlt
    exact ⟨(s, max (y a) (y b)), (s, min (y a + a) (y b + b)), fun e ↦ hlt.ne (congrArg Prod.snd e),
      convex.segment_subset
        ⟨⟨⟨h₁, h₂⟩, le_max_left _ _, h₅.le⟩, ⟨h₃, h₄⟩, le_max_right _ _, h₆.le⟩
        ⟨⟨⟨h₁, h₂⟩, (le_max_left _ _).trans hlt.le, min_le_left _ _⟩, ⟨h₃, h₄⟩,
          (le_max_right _ _).trans hlt.le, min_le_right _ _⟩⟩
  · obtain ⟨s, h₁, h₂, h₃, h₄⟩ : ∃ s, y a ≤ s ∧ s ≤ y a + a ∧ y b ≤ s ∧ s ≤ y b + b := by
      rcases h with h | h
      · exact ⟨y b, by linarith, by linarith, le_rfl, by linarith⟩
      · exact ⟨y a, le_rfl, by linarith, by linarith, by linarith⟩
    obtain ⟨h₅, h₆⟩ := lt_min_iff.mp hlt
    exact ⟨(max (x a) (x b), s), (min (x a + a) (x b + b), s), fun e ↦ hlt.ne (congrArg Prod.fst e),
      convex.segment_subset
        ⟨⟨⟨le_max_left _ _, h₅.le⟩, h₁, h₂⟩, ⟨le_max_right _ _, h₆.le⟩, h₃, h₄⟩
        ⟨⟨⟨(le_max_left _ _).trans hlt.le, min_le_left _ _⟩, h₁, h₂⟩,
          ⟨(le_max_right _ _).trans hlt.le, min_le_right _ _⟩, h₃, h₄⟩⟩

/-- **The 18 connected squares in a tiling of the plane.** There is a tiling of the plane with one
square of each side `1, 2, 3, …` in which, for each `n ≤ 18`, the squares `1, …, n` are connected
along segments. -/
theorem exists_tiling : ∃ x y : ℕ → ℤ, IsTiling {n | 1 ≤ n} (fun n ↦ x n) (fun n ↦ y n) ∧
    ∀ n ≤ 18, ConnectedBy (ShareSegment (fun n ↦ x n) (fun n ↦ y n)) n := by
  obtain ⟨U, x₁, y₁, p, q, w, l, hext, hbox⟩ := fills_core.exists_box fun c i hn ↦
    side_ne_core (exists_mem_core hn) c i rfl
  obtain ⟨x, y, hsame, h⟩ := hbox.exists_plane
  refine ⟨x, y, isTiling_of_cells h, fun n hn ↦ ?_⟩
  have pos : ∀ k ∈ coreU, x k = coreX k ∧ y k = coreY k := fun k hk ↦
    ⟨(hsame k (hext.sub hk)).1.trans (hext.same k hk).1,
      (hsame k (hext.sub hk)).2.trans (hext.same k hk).2⟩
  let r : ℕ → ℕ → Prop := fun a b ↦ a ∈ Set.Icc 1 n ∧ b ∈ Set.Icc 1 n ∧
    ShareSegment (fun n ↦ x n) (fun n ↦ y n) a b
  have hsymm : Std.Symm r := ⟨fun a b ⟨ha, hb, c, d, hcd, hs⟩ ↦
    ⟨hb, ha, c, d, hcd, Set.inter_comm _ _ ▸ hs⟩⟩
  have one : ∀ i, 1 ≤ i → i ≤ n → Relation.ReflTransGen r i 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi hin
      rcases hi.eq_or_lt with rfl | hi2
      · exact .refl
      have hiU := mem_coreU hi (hin.trans hn)
      obtain ⟨j, hj, hji, hs⟩ := core_connected _ (exists_mem_core hiU) hi2 (hin.trans hn)
      obtain ⟨hj1, hjx, hjy⟩ := core_pos j hj
      have hjU : j.1 ∈ coreU := List.mem_toFinset.mpr (List.mem_map_of_mem hj)
      refine .head ⟨⟨hi, hin⟩, ⟨hj1, hji.le.trans hin⟩, shareSegment_of_le ?_⟩
        (ih _ hji hj1 (hji.le.trans hin))
      rw [← hjx, ← hjy, ← (pos _ hjU).1, ← (pos _ hjU).2] at hs
      simp only [← (pos _ hiU).1, ← (pos _ hiU).2] at hs
      exact_mod_cast hs
  exact fun i hi j hj ↦ (one i hi.1 hi.2).trans
    (Relation.ReflTransGen.stdSymm.symm _ _ (one j hj.1 hj.2))

end ConnectedPlane
