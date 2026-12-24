module

public import MoreTilings.SurfaceStatement
public import SquareTilings.Avoiding
public import SquareTilings.Tools
import Mathlib.Tactic

/-!
# Partitions of a rectangle into rectangles

`IsPartition W H R` says that the rectangles `R i` tile `[0, W) × [0, H)`. Tilings of the parts
by different squares combine to a tiling of the whole (`IsPartition.glue`). `fill_long` is the
filling lemma for rectangles that may be long: they are first cut along a grid.
-/

@[expose] public section

namespace MoreTilings
open Finset SquareTilings

/-- The rectangles `R i` tile the rectangle `[0, W) × [0, H)`. -/
def IsPartition (W H : ℕ) {ι : Type} (R : ι → Rect) : Prop :=
  (∀ i, (R i).x + (R i).w ≤ W ∧ (R i).y + (R i).h ≤ H) ∧
    ∀ u v, u < W → v < H → ∃! i, (R i).Contains u v

variable {ι : Type} {W H : ℕ} {R : ι → Rect}

theorem IsPartition.comp_equiv {κ : Type} (h : IsPartition W H R) (e : κ ≃ ι) :
    IsPartition W H (R ∘ e) := by
  refine ⟨fun i => h.1 (e i), fun u v hu hv => ?_⟩
  obtain ⟨i, hi, hu⟩ := h.2 u v hu hv
  refine ⟨e.symm i, by simpa using hi, fun j hj => ?_⟩
  rw [← hu (e j) hj, e.symm_apply_apply]

/-- Tilings of the parts by different squares tile the whole. -/
theorem IsPartition.glue [Fintype ι] (h : IsPartition W H R) {S : ι → Finset ℕ}
    (hS : ∀ i, TilesRect (R i).w (R i).h (S i)) (hd : ∀ i j x, x ∈ S i → x ∈ S j → i = j) :
    TilesRect W H (univ.biUnion S) := by
  classical
  obtain ⟨_, x, y, hb, ht⟩ := SquareTilings.glue (κ := Unit) (fun i => (R i).x)
    (fun i => (R i).y) (fun _ => ()) hS hd
  refine ⟨x, y, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hn
    have h1 := hb i n hi
    have h2 := h.1 i
    omega
  · intro u v hu hv
    obtain ⟨i, hi, huniq⟩ := h.2 u v hu hv
    obtain ⟨n, ⟨hn, hc⟩, hnu⟩ := ht i u v hi.1.1 hi.1.2 hi.2.1 hi.2.2
    refine ⟨n, ⟨mem_biUnion.2 ⟨i, mem_univ i, hn⟩, hc⟩, ?_⟩
    rintro n' ⟨hn', hc'⟩
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hn'
    have h1 := hb j n' hj
    have h2 := hc'
    unfold Covers at h2
    obtain rfl := huniq j ⟨by omega, by omega⟩
    exact hnu n' ⟨hj, hc'⟩

theorem IsPartition.area_le [Fintype ι] (h : IsPartition W H R) :
    ∑ i, (R i).w * (R i).h ≤ W * H := by
  classical
  let C (i : ι) : Finset (ℕ × ℕ) :=
    Ico (R i).x ((R i).x + (R i).w) ×ˢ Ico (R i).y ((R i).y + (R i).h)
  have hC (i : ι) : #(C i) = (R i).w * (R i).h := by simp [C]
  have hmem (i : ι) (q : ℕ × ℕ) : q ∈ C i ↔ (R i).Contains q.1 q.2 := by
    simp [C, Rect.Contains]
  have hin (i : ι) (q : ℕ × ℕ) (hq : q ∈ C i) : q.1 < W ∧ q.2 < H := by
    have h1 := (hmem i q).1 hq
    have h2 := h.1 i
    unfold Rect.Contains at h1
    omega
  calc
    ∑ i, (R i).w * (R i).h = #(univ.biUnion C) := by
      rw [card_biUnion]
      · exact sum_congr rfl fun i _ => (hC i).symm
      · intro i _ j _ hij
        refine disjoint_left.2 fun q hi hj => hij ?_
        obtain ⟨h1, h2⟩ := hin i q hi
        exact (h.2 _ _ h1 h2).unique ((hmem i q).1 hi) ((hmem j q).1 hj)
    _ ≤ #(range W ×ˢ range H) := by
      refine card_le_card fun q hq => ?_
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 hq
      simpa using hin i q hi
    _ = W * H := by simp

/-- A rectangle with sides at least `N` can be cut into rectangles with sides in `[N, 2N]`. -/
theorem exists_grid {N : ℕ} (hN : 0 < N) (hW : N ≤ W) (hH : N ≤ H) :
    ∃ R : Fin (W / N) × Fin (H / N) → Rect, IsPartition W H R ∧
      ∀ q, N ≤ (R q).w ∧ (R q).w ≤ 2 * N ∧ N ≤ (R q).h ∧ (R q).h ≤ 2 * N := by
  obtain ⟨o, l, h1, h2, h3⟩ := axis (V := W) hN
  obtain ⟨o', l', h1', h2', h3'⟩ := axis (V := H) hN
  refine ⟨fun q => ⟨o q.1, o' q.2, l q.1, l' q.2⟩, ⟨fun q => ⟨(h1 q.1).2.2, (h1' q.2).2.2⟩, ?_⟩,
    fun q => ⟨(h1 q.1).1, (h1 q.1).2.1, (h1' q.2).1, (h1' q.2).2.1⟩⟩
  intro u v hu hv
  obtain ⟨i, hi⟩ := h2 hW u hu
  obtain ⟨j, hj⟩ := h2' hH v hv
  refine ⟨(i, j), ⟨hi, hj⟩, ?_⟩
  rintro ⟨i', j'⟩ ⟨hi', hj'⟩
  rw [h3 u i' i hi'.1 hi'.2 hi.1 hi.2, h3' v j' j hj'.1 hj'.2 hj.1 hj.2]

/-- **Filling long rectangles.** Rectangles with sides at least `N`, and one `N × N` cell for each
centre `c k`, are tiled at once by different squares. All squares except the centres have
sides between `N ^ 0.995` and `N / 8`, and there are at most `65 N ^ 0.01` squares per cell. -/
theorem fill_long : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (w h : ι → ℕ)
    (c : κ → ℕ), (∀ i, N ≤ w i ∧ N ≤ h i) → (∀ k, c k ≠ 0 ∧ 4 * c k ≤ N) →
    Function.Injective c →
    (65 * (∑ i, w i / N * (h i / N) + Fintype.card κ)) ^ 25 ≤ N ^ 24 →
    ∃ S : ι ⊕ κ → Finset ℕ, (∀ i, TilesRect (w i) (h i) (S (.inl i))) ∧
      (∀ k, TilesRect N N (S (.inr k)) ∧ c k ∈ S (.inr k)) ∧
      (∀ p, ∀ x ∈ S p, (∃ k, x = c k) ∨ (N ^ 995 ≤ x ^ 1000 ∧ 8 * x ≤ N)) ∧
      (∀ p q x, x ∈ S p → x ∈ S q → p = q) ∧
      ((#(univ.biUnion S) : ℕ) : ℝ) ≤
        (65 * (∑ i, w i / N * (h i / N) + Fintype.card κ) : ℕ) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
  classical
  obtain ⟨N₀, H⟩ := stage
  refine ⟨max N₀ 1, ?_⟩
  intro N hN ι κ _ _ w h c hw hc hinj hb
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  choose R hR hRs using fun i => exists_grid hN1 (hw i).1 (hw i).2
  let Cell : Type := (Σ i, Fin (w i / N) × Fin (h i / N)) ⊕ κ
  let c' : Cell → ℕ := Sum.elim (fun _ => 0) c
  have hcard : Fintype.card Cell = ∑ i, w i / N * (h i / N) + Fintype.card κ := by
    simp [Cell, Fintype.card_sigma]
  have hroot := one_le_root hN1
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := H N (le_of_max_le_left hN)
    (Sum.elim (fun q => (R q.1 q.2).w) fun _ => N : Cell → ℕ)
    (Sum.elim (fun q => (R q.1 q.2).h) fun _ => N) c' ∅
    (by
      rintro (⟨i, q⟩ | k)
      · obtain ⟨g1, g2, g3, g4⟩ := hRs i q
        exact ⟨g1, g2, g3, g4⟩
      · simp only [Sum.elim_inr]; omega)
    (by
      rintro (q | k)
      · exact Nat.zero_le _
      · exact (hc k).2)
    (by
      rintro (q | k) (q' | k') e h0
      · exact absurd rfl h0
      · exact absurd rfl h0
      · exact absurd e h0
      · rw [hinj e])
    (by
      have h1 := budget hN1 hb
      rw [card_empty, Nat.cast_zero, zero_add, hcard]
      refine le_trans ?_ h1
      rw [Nat.cast_mul, mul_comm ((65 : ℕ) : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      push_cast
      linarith)
  refine ⟨Sum.elim (fun i => univ.biUnion fun q => S (.inl ⟨i, q⟩)) fun k => S (.inr k),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine (hR i).glue (fun q => s1 (.inl ⟨i, q⟩)) fun q q' x hx hx' => ?_
    simpa using s5 _ _ x hx hx'
  · exact fun k => ⟨s1 (.inr k), s2 (.inr k) (hc k).1⟩
  · have key (p : Cell) (x : ℕ) (hx : x ∈ S p) :
        (∃ k, x = c k) ∨ (N ^ 995 ≤ x ^ 1000 ∧ 8 * x ≤ N) := by
      rcases s3 p x hx with rfl | ⟨-, -, g⟩
      · rcases p with q | k
        · -- a centre 0 would be a square of side 0
          obtain ⟨X, Y, g, -⟩ := s1 (.inl q)
          exact absurd (g _ hx).1 (by simp [c'])
        · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr g
    rintro (i | k) x hx
    · obtain ⟨q, -, hq⟩ := mem_biUnion.1 hx
      exact key _ x hq
    · exact key _ x hx
  · rintro (i | k) (i' | k') x hx hx'
    · obtain ⟨q, -, hq⟩ := mem_biUnion.1 hx
      obtain ⟨q', -, hq'⟩ := mem_biUnion.1 hx'
      have := congrArg (Sum.elim (fun p => some p.1) fun _ => none) (s5 _ _ x hq hq')
      simpa using this
    · obtain ⟨q, -, hq⟩ := mem_biUnion.1 hx
      exact absurd (s5 _ _ x hq hx') (by simp)
    · obtain ⟨q', -, hq'⟩ := mem_biUnion.1 hx'
      exact absurd (s5 _ _ x hx hq') (by simp)
    · have := s5 _ _ x hx hx'
      simpa using this
  · have hsub : univ.biUnion (Sum.elim (fun i => univ.biUnion fun q => S (.inl ⟨i, q⟩))
        fun k => S (.inr k)) ⊆ univ.biUnion S := by
      intro x hx
      obtain ⟨i | k, -, hi⟩ := mem_biUnion.1 hx
      · obtain ⟨q, -, hq⟩ := mem_biUnion.1 hi
        exact mem_biUnion.2 ⟨_, mem_univ _, hq⟩
      · exact mem_biUnion.2 ⟨_, mem_univ _, hi⟩
    calc
      _ ≤ ((∑ p, #(S p) : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ = ∑ p, (#(S p) : ℝ) := by push_cast; rfl
      _ ≤ ∑ _p : Cell, 65 * (N : ℝ) ^ ((1 : ℝ) / 100) :=
        sum_le_sum fun p _ => (s4 p).trans (by linarith)
      _ = _ := by
        rw [sum_const, card_univ, hcard, nsmul_eq_mul]
        push_cast
        ring

/-- Bound for the number of grid cells by the area. -/
theorem sum_cells_le [Fintype ι] {N a : ℕ} (hN : 0 < N) (w h : ι → ℕ)
    (ha : ∑ i, w i * h i ≤ a * (N * N)) : ∑ i, w i / N * (h i / N) ≤ a := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hN hN)
  refine le_trans ?_ ha
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  calc
    w i / N * (h i / N) * (N * N) = (w i / N * N) * (h i / N * N) := by ring
    _ ≤ w i * h i := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

/-- A square is tiled by itself. -/
theorem tilesRect_self {n : ℕ} (hn : 1 ≤ n) : TilesRect n n {n} := by
  refine ⟨fun _ => 0, fun _ => 0, ?_, fun u v hu hv => ⟨n, ?_, ?_⟩⟩
  · intro m hm
    obtain rfl := mem_singleton.1 hm
    dsimp only
    omega
  · refine ⟨mem_singleton_self n, ?_⟩
    unfold Covers
    dsimp only
    omega
  · rintro m ⟨hm, -⟩
    exact mem_singleton.1 hm

/-- An L-shaped margin around a square of side `b` in a square of side `c`. -/
theorem corner_partition {b c : ℕ} (hbc : b ≤ c) :
    IsPartition c c ![⟨0, 0, b, b⟩, ⟨b, 0, c - b, c⟩, ⟨0, b, b, c - b⟩] := by
  constructor
  · intro i
    fin_cases i <;> simp <;> omega
  · intro u v hu hv
    by_cases h1 : b ≤ u
    · refine ⟨1, ?_, fun i hi => ?_⟩
      · simp [Rect.Contains]; omega
      · fin_cases i <;> simp [Rect.Contains] at hi ⊢ <;> omega
    · by_cases h2 : b ≤ v
      · refine ⟨2, ?_, fun i hi => ?_⟩
        · simp [Rect.Contains]; omega
        · fin_cases i <;> simp [Rect.Contains] at hi ⊢ <;> omega
      · refine ⟨0, ?_, fun i hi => ?_⟩
        · simp [Rect.Contains]; omega
        · fin_cases i <;> simp [Rect.Contains] at hi ⊢ <;> omega

end MoreTilings
