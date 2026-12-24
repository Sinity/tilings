module

public import TileGcd.Small
public import SquareTilings.Tools
import Mathlib.Tactic

@[expose] public section

/-!
# Squares and rectangles

Let `m ≥ 2`. In the primitive perfect squared squares whose side is divisible by `m`, and in the
primitive perfect squared rectangles with both sides divisible by `m`, the least number of tiles
whose side is not divisible by `m` is the same (`least_nonmult`).

Place the rectangle near the middle of a large square and extend its sides like a pinwheel. The
rest consists of four rectangles with sides divisible by `m`. Divide them by `m`, fill them by the
filling lemma `SquareTilings.avoiding`, and multiply by `m` (`surround`).
-/

namespace TileGcd
open Finset SquareParity SquareTilings

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-! ## The two models of a tiling -/

/-- The tiles of a dissection cover every unit cell once. -/
theorem Rect.tilesRect (h : Rect W H S x y) : TilesRect W H S := by
  refine ⟨x, y, h.fits, fun u v hu hv => ?_⟩
  have hc : (u, v) ∈ S.biUnion (cells x y) := by simp [cover_cells h, hu, hv]
  obtain ⟨i, hi, hc⟩ := mem_biUnion.mp hc
  simp only [cells, seg, mem_product, mem_Ico] at hc
  refine ⟨i, ⟨hi, by unfold Covers; omega⟩, ?_⟩
  rintro j ⟨hj, hcj⟩
  unfold Covers at hcj
  by_contra ne
  have := h.apart j hj i hi ne
  omega

/-- Squares that cover every unit cell once have the area of the board. -/
theorem area_of_tilesRect (h : TilesRect W H S) : ∑ i ∈ S, i ^ 2 = W * H := by
  obtain ⟨x, y, fits, cover⟩ := h
  have hcells : S.biUnion (cells x y) = range W ×ˢ range H := by
    ext ⟨u, v⟩
    simp only [mem_biUnion, cells, seg, mem_product, mem_Ico, mem_range]
    constructor
    · rintro ⟨i, hi, hc⟩
      have := fits i hi
      omega
    · rintro ⟨hu, hv⟩
      obtain ⟨i, ⟨hi, hc⟩, -⟩ := cover u v hu hv
      unfold Covers at hc
      exact ⟨i, hi, by omega⟩
  have hdis : (S : Set ℕ).PairwiseDisjoint (cells x y) := by
    intro i hi j hj ne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨u, v⟩ h1 h2
    simp only [cells, seg, mem_product, mem_Ico] at h1 h2
    have := fits i hi
    exact ne ((cover u v (by omega) (by omega)).unique ⟨hi, by unfold Covers; omega⟩
      ⟨hj, by unfold Covers; omega⟩)
  have := congrArg card hcells
  rw [card_biUnion hdis, card_product, card_range, card_range] at this
  rw [← this]
  exact sum_congr rfl fun i _ => by simp [cells, seg, sq]

/-- Two or more squares that cover every unit cell once form a dissection. -/
theorem exists_rect_of_tilesRect (h : TilesRect W H S) (hW : 0 < W) (hH : 0 < H)
    (h2 : 2 ≤ S.card) : ∃ x y, Rect W H S x y := by
  have area := area_of_tilesRect h
  obtain ⟨x, y, fits, cover⟩ := h
  refine ⟨x, y, hW, hH, h2, fits, fun i hi j hj ne => ?_, area⟩
  by_contra! hno
  have fi := fits i hi
  have fj := fits j hj
  refine ne ((cover (max (x i) (x j)) (max (y i) (y j)) (by omega) (by omega)).unique
    ⟨hi, ?_⟩ ⟨hj, ?_⟩) <;> unfold Covers <;> omega

/-- Multiply all coordinates of a tiling by `t`. -/
theorem tilesRect_mul {t : ℕ} (ht : 0 < t) (h : TilesRect W H S) :
    TilesRect (t * W) (t * H) (S.image (t * ·)) := by
  obtain ⟨x, y, fits, cover⟩ := h
  have hcov (j u v : ℕ) : Covers (t * x (t * j / t)) (t * y (t * j / t)) (t * j) u v ↔
      Covers (x j) (y j) j (u / t) (v / t) := by
    simp only [Covers, Nat.mul_div_cancel_left _ ht, ← Nat.mul_add]
    simp only [Nat.le_div_iff_mul_le ht, Nat.div_lt_iff_lt_mul ht, Nat.mul_comm t]
  refine ⟨fun n => t * x (n / t), fun n => t * y (n / t), fun n hn => ?_, fun u v hu hv => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    obtain ⟨h1, h2, h3⟩ := fits j hj
    simp only [Nat.mul_div_cancel_left _ ht, ← Nat.mul_add]
    exact ⟨Nat.mul_pos ht h1, Nat.mul_le_mul_left t h2, Nat.mul_le_mul_left t h3⟩
  · obtain ⟨j, ⟨hj, hc⟩, huniq⟩ := cover (u / t) (v / t) (Nat.div_lt_of_lt_mul hu)
      (Nat.div_lt_of_lt_mul hv)
    refine ⟨t * j, ⟨mem_image_of_mem _ hj, (hcov j u v).mpr hc⟩, ?_⟩
    rintro n ⟨hn, hcn⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact congrArg (t * ·) (huniq i ⟨hi, (hcov i u v).mp hcn⟩)

/-! ## The pinwheel -/

/-- A `W × H` rectangle at `(A, A)` and four rectangles around it tile a larger rectangle. -/
theorem pinwheel {A C D : ℕ} {T : Fin 5 → Finset ℕ}
    (hT : ∀ i, TilesRect (![W, A + W, C, W + C, A] i) (![H, A, A + H, D, H + D] i) (T i))
    (hd : ∀ i j n, n ∈ T i → n ∈ T j → i = j) :
    TilesRect (A + W + C) (A + H + D) (univ.biUnion T) := by
  obtain ⟨_, x, y, hb, ht⟩ := glue (κ := Unit) ![A, 0, A + W, A, 0] ![A, 0, 0, A + H, A]
    (fun _ => ()) hT hd
  have inside (i : Fin 5) : ![A, 0, A + W, A, 0] i + ![W, A + W, C, W + C, A] i ≤ A + W + C ∧
      ![A, 0, 0, A + H, A] i + ![H, A, A + H, D, H + D] i ≤ A + H + D := by
    fin_cases i <;> simp <;> omega
  have cell (u v : ℕ) (hu : u < A + W + C) (hv : v < A + H + D) : ∃ i : Fin 5,
      ![A, 0, A + W, A, 0] i ≤ u ∧ u < ![A, 0, A + W, A, 0] i + ![W, A + W, C, W + C, A] i ∧
      ![A, 0, 0, A + H, A] i ≤ v ∧ v < ![A, 0, 0, A + H, A] i + ![H, A, A + H, D, H + D] i := by
    simp [Fin.exists_fin_succ]
    omega
  have uniq (u v : ℕ) (i j : Fin 5)
      (hi : ![A, 0, A + W, A, 0] i ≤ u ∧ u < ![A, 0, A + W, A, 0] i + ![W, A + W, C, W + C, A] i ∧
        ![A, 0, 0, A + H, A] i ≤ v ∧ v < ![A, 0, 0, A + H, A] i + ![H, A, A + H, D, H + D] i)
      (hj : ![A, 0, A + W, A, 0] j ≤ u ∧ u < ![A, 0, A + W, A, 0] j + ![W, A + W, C, W + C, A] j ∧
        ![A, 0, 0, A + H, A] j ≤ v ∧ v < ![A, 0, 0, A + H, A] j + ![H, A, A + H, D, H + D] j) :
      i = j := by
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> omega
  refine ⟨x, y, fun n hn => ?_, fun u v hu hv => ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.mp hn
    have h1 := hb i n hi
    have h2 := inside i
    omega
  · obtain ⟨i, hi⟩ := cell u v hu hv
    obtain ⟨n, ⟨hn, hc⟩, huniq⟩ := ht i u v hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    refine ⟨n, ⟨mem_biUnion.mpr ⟨i, mem_univ i, hn⟩, hc⟩, ?_⟩
    rintro n' ⟨hn', hc'⟩
    obtain ⟨j, -, hj⟩ := mem_biUnion.mp hn'
    have h1 := hb j n' hj
    have h2 := hc'
    unfold Covers at h2
    obtain rfl := uniq u v i j hi (by omega)
    exact huniq n' ⟨hj, hc'⟩

/-- A rectangle whose sides are multiples of `t`, tiled by different squares, is part of a tiling
by different squares of the square of side `t * L`, for every large `L`. The sides of all new
squares are multiples of `t`. -/
theorem surround {t : ℕ} (ht : 0 < t) (hS : TilesRect (t * W) (t * H) S) :
    ∃ L₀, ∀ L ≥ L₀, ∃ S', S ⊆ S' ∧ TilesRect (t * L) (t * L) S' ∧ ∀ i ∈ S', i ∉ S → t ∣ i := by
  obtain ⟨N₀, fill⟩ := avoiding
  let X := S.image (· / t)
  refine ⟨2 * (N₀ + (X.card + 64) ^ 25 + 8 * (W + H + 1)), fun L hL => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = L / 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, L = A + W + C := ⟨L - (A + W), by omega⟩
  obtain ⟨D, hD⟩ : ∃ D, L = A + H + D := ⟨L - (A + H), by omega⟩
  have room : (X.card : ℝ) + 16 * Fintype.card (Fin 4) * (A : ℝ) ^ ((1 : ℝ) / 100) ≤
      (A : ℝ) ^ ((97 : ℝ) / 100) := by
    have h1 := budget (a := X.card + 64) (N := A) (by omega)
      ((by omega : (X.card + 64) ^ 25 ≤ A).trans (Nat.le_self_pow (by norm_num) A))
    have h2 := one_le_root (N := A) (by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) X.card)
    push_cast at h1
    rw [Fintype.card_fin]
    push_cast
    linarith
  obtain ⟨T, tiles, avoid, -, sep⟩ := fill A (by omega) ![A + W, C, W + C, A] ![A, A + H, D, H + D]
    X (fun i => by fin_cases i <;> simp <;> omega) room
  let T' : Fin 5 → Finset ℕ := Fin.cons S fun i => (T i).image (t * ·)
  have new (i : Fin 4) {n : ℕ} (hn : n ∈ (T i).image (t * ·)) : n ∉ S := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    exact fun hS => (avoid i j hj).1 (mem_image.mpr ⟨_, hS, Nat.mul_div_cancel_left _ ht⟩)
  have h1 : TilesRect (t * A + t * W + t * C) (t * A + t * H + t * D) (univ.biUnion T') := by
    refine pinwheel (fun i => ?_) fun i j n => ?_
    · refine Fin.cases hS (fun i => ?_) i
      have := tilesRect_mul ht (tiles i)
      change TilesRect _ _ ((T i).image (t * ·))
      fin_cases i <;> simpa [Nat.mul_add] using this
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun _ _ => rfl
      · exact fun h1 h2 => absurd h1 (new j h2)
      · exact fun h1 h2 => absurd h2 (new i h1)
      · intro h1 h2
        obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
        obtain ⟨b, hb, e⟩ := mem_image.mp h2
        obtain rfl := Nat.eq_of_mul_eq_mul_left ht e
        rw [sep i j b ha hb]
  refine ⟨_, subset_biUnion_of_mem T' (mem_univ 0), ?_, fun n hn hnS => ?_⟩
  · rwa [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← hC, ← hD] at h1
  · obtain ⟨i, -, hi⟩ := mem_biUnion.mp hn
    revert hi
    refine Fin.cases (fun hi => absurd hi hnS) (fun i hi => ?_) i
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    exact Dvd.intro _ rfl

/-! ## The least number of nonmultiples -/

/-- For every primitive perfect squared rectangle with both sides divisible by `m` there is a
primitive perfect squared square with side divisible by `m` that uses all sides of the rectangle
and has the same nonmultiples of `m`. -/
theorem exists_square (h : Rect W H S x y) (hg : S.gcd id = 1) {m : ℕ} (hW : m ∣ W)
    (hH : m ∣ H) : ∃ (n : ℕ) (S' : Finset ℕ) (x' y' : ℕ → ℕ), Rect n n S' x' y' ∧
      S'.gcd id = 1 ∧ m ∣ n ∧ S ⊆ S' ∧ nonmult m S' = nonmult m S := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hW h.posW
  obtain ⟨W', rfl⟩ := hW
  obtain ⟨H', rfl⟩ := hH
  obtain ⟨L₀, hL⟩ := surround hm h.tilesRect
  obtain ⟨S', sub, tiles, new⟩ := hL (L₀ + 1) (by omega)
  have pos : 0 < m * (L₀ + 1) := by positivity
  obtain ⟨x', y', h'⟩ :=
    exists_rect_of_tilesRect tiles pos pos (h.nontrivial.trans (card_le_card sub))
  refine ⟨_, S', x', y', h', Nat.dvd_one.mp (hg ▸ Finset.gcd_mono sub), Dvd.intro _ rfl, sub, ?_⟩
  ext i
  simp only [nonmult, mem_filter]
  exact ⟨fun ⟨hi, hn⟩ => ⟨by_contra fun hS => hn (new i hi hS), hn⟩, fun ⟨hi, hn⟩ => ⟨sub hi, hn⟩⟩

/-- For every `m` there is a primitive perfect squared square with side divisible by `m`. -/
theorem exists_square_dvd {m : ℕ} (hm : 0 < m) : ∃ (n : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect n n S x y ∧ S.gcd id = 1 ∧ m ∣ n := by
  have unit : TilesRect (1 * 1) (1 * 1) {1} :=
    ⟨fun _ => 0, fun _ => 0, by simp, fun u v hu hv => ⟨1, by simp [Covers]; omega, by simp⟩⟩
  obtain ⟨L₀, hL⟩ := surround one_pos unit
  have large : L₀ + 2 ≤ m * (L₀ + 2) := Nat.le_mul_of_pos_left _ hm
  obtain ⟨S, sub, tiles, -⟩ := hL (m * (L₀ + 2)) (by omega)
  rw [one_mul] at tiles
  have one : 1 ∈ S := sub (mem_singleton_self 1)
  have card : 2 ≤ S.card := by
    by_contra! hc
    have e : S = {1} := (eq_of_subset_of_card_le sub (by simp; omega)).symm
    have := area_of_tilesRect tiles
    rw [e, sum_singleton] at this
    nlinarith
  obtain ⟨x, y, h⟩ := exists_rect_of_tilesRect tiles (by omega) (by omega) card
  exact ⟨_, S, x, y, h, Nat.dvd_one.mp (Finset.gcd_dvd (f := id) one), Dvd.intro _ rfl⟩

/-- The numbers of tiles with side not divisible by `m` in the primitive perfect squared
rectangles with both sides divisible by `m`. -/
def rectCounts (m : ℕ) : Set ℕ :=
  {k | ∃ (W H : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ), Rect W H S x y ∧ S.gcd id = 1 ∧ m ∣ W ∧ m ∣ H ∧
    (nonmult m S).card = k}

/-- The numbers of tiles with side not divisible by `m` in the primitive perfect squared squares
with side divisible by `m`. -/
def squareCounts (m : ℕ) : Set ℕ :=
  {k | ∃ (n : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ), Rect n n S x y ∧ S.gcd id = 1 ∧ m ∣ n ∧
    (nonmult m S).card = k}

/-- Squares and rectangles have the same numbers of nonmultiples of `m`. -/
theorem squareCounts_eq (m : ℕ) : squareCounts m = rectCounts m := by
  ext k
  constructor
  · rintro ⟨n, S, x, y, h, hg, hn, hk⟩
    exact ⟨n, n, S, x, y, h, hg, hn, hn, hk⟩
  · rintro ⟨W, H, S, x, y, h, hg, hW, hH, hk⟩
    obtain ⟨n, S', x', y', h', hg', hn, -, e⟩ := exists_square h hg hW hH
    exact ⟨n, S', x', y', h', hg', hn, by rw [e, hk]⟩

/-- **Squares and rectangles.** The least number of tiles with side not divisible by `m` in a
primitive perfect squared square with side divisible by `m` exists, and it is also the least
number in a primitive perfect squared rectangle with both sides divisible by `m`. -/
theorem least_nonmult {m : ℕ} (hm : 0 < m) :
    ∃ k, IsLeast (squareCounts m) k ∧ IsLeast (rectCounts m) k := by
  obtain ⟨n, S, x, y, h, hg, hn⟩ := exists_square_dvd hm
  have least : IsLeast (squareCounts m) (sInf (squareCounts m)) :=
    ⟨Nat.sInf_mem ⟨_, n, S, x, y, h, hg, hn, rfl⟩, fun _ => Nat.sInf_le⟩
  exact ⟨_, least, squareCounts_eq m ▸ least⟩

end TileGcd
