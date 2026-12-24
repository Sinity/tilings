module

public import ConnectedSquares.Sound
public import ConnectedSquares.Statement

/-!
# From real to integer positions

`exists_tiling` turns a tiling of the plane in which `1, …, n` are connected for all `n ≤ K` into a
`Tiling K`, by rounding down all coordinates. `false_of_refuted` uses the symmetries of the square
lattice to put the square of side 2 into one of two positions relative to the unit square.
-/

@[expose] public section

namespace ConnectedSquares
open Set

variable {S : Set ℕ} {x y : ℕ → ℝ} {K : ℕ}

theorem mem_square {n : ℕ} {p : ℝ × ℝ} : p ∈ square x y n ↔
    (x n ≤ p.1 ∧ p.1 ≤ x n + n) ∧ (y n ≤ p.2 ∧ p.2 ≤ y n + n) := Iff.rfl

theorem mem_interior_square {n : ℕ} {p : ℝ × ℝ} : p ∈ interior (square x y n) ↔
    (x n < p.1 ∧ p.1 < x n + n) ∧ (y n < p.2 ∧ p.2 < y n + n) := by
  rw [square, interior_prod_eq, interior_Icc, interior_Icc]
  rfl

/-- Two different tiles are separated by a horizontal or vertical line. -/
theorem IsTiling.apart (h : IsTiling S x y) {m n : ℕ} (hm : m ∈ S) (hn : n ∈ S) (hmn : m ≠ n) :
    x m + m ≤ x n ∨ x n + n ≤ x m ∨ y m + m ≤ y n ∨ y n + n ≤ y m := by
  by_contra! H
  obtain ⟨h₁, h₂, h₃, h₄⟩ := H
  have pm : (0 : ℝ) < m := by exact_mod_cast h.pos m hm
  have pn : (0 : ℝ) < n := by exact_mod_cast h.pos n hn
  obtain ⟨u, hu, hu'⟩ : ∃ u, max (x m) (x n) < u ∧ u < min (x m + m) (x n + n) :=
    exists_between (by simp [*])
  obtain ⟨v, hv, hv'⟩ : ∃ v, max (y m) (y n) < v ∧ v < min (y m + m) (y n + n) :=
    exists_between (by simp [*])
  rw [max_lt_iff] at hu hv
  rw [lt_min_iff] at hu' hv'
  exact Set.disjoint_left.1 (h.disjoint hm hn hmn)
    (mem_interior_square (p := (u, v)).2 ⟨⟨hu.1, hu'.1⟩, hv.1, hv'.1⟩)
    (mem_interior_square.2 ⟨⟨hu.2, hu'.2⟩, hv.2, hv'.2⟩)

/-- An open interval of length at least one that comes near `[i, i + 1]` contains a half-integer
near `i`. -/
theorem exists_half {a n : ℝ} {i : ℤ} (hn : 1 ≤ n) (h₁ : a ≤ i + 1) (h₂ : i ≤ a + n) :
    ∃ t ∈ Icc (2 * i - 2) (2 * i + 3), a < (t : ℝ) / 2 ∧ (t : ℝ) / 2 < a + n := by
  have l₁ := le_max_left a ((i : ℝ) - 1)
  have l₂ := le_max_right a ((i : ℝ) - 1)
  have l₃ : max a ((i : ℝ) - 1) ≤ i + 1 := max_le h₁ (by linarith)
  have l₄ : max a ((i : ℝ) - 1) + 1 ≤ a + n := by
    rcases max_choice a ((i : ℝ) - 1) with e | e <;> rw [e] <;> linarith
  generalize max a ((i : ℝ) - 1) = L at *
  have f₁ := Int.floor_le (2 * L)
  have f₂ := Int.lt_floor_add_one (2 * L)
  refine ⟨⌊2 * L⌋ + 1, ⟨?_, ?_⟩, ?_, ?_⟩
  · have : 2 * i - 2 ≤ ⌊2 * L⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  · have : ⌊2 * L⌋ < 2 * i + 3 := Int.floor_lt.2 (by push_cast; linarith)
    omega
  · push_cast; linarith
  · push_cast; linarith

/-- Only finitely many tiles come near a given cell. -/
theorem IsTiling.finite_near (h : IsTiling S x y) (i j : ℤ) :
    {n ∈ S | (x n ≤ i + 1 ∧ i ≤ x n + n) ∧ (y n ≤ j + 1 ∧ j ≤ y n + n)}.Finite := by
  have one : ∀ n ∈ S, (1 : ℝ) ≤ n := fun n hn => by exact_mod_cast h.pos n hn
  have key : ∀ n : ℕ, ∃ t : ℤ × ℤ,
      n ∈ {n ∈ S | (x n ≤ i + 1 ∧ i ≤ x n + n) ∧ (y n ≤ j + 1 ∧ j ≤ y n + n)} →
      t ∈ Icc (2 * i - 2) (2 * i + 3) ×ˢ Icc (2 * j - 2) (2 * j + 3) ∧
        ((t.1 : ℝ) / 2, (t.2 : ℝ) / 2) ∈ interior (square x y n) := by
    intro n
    by_cases hn : n ∈ {n ∈ S | (x n ≤ i + 1 ∧ i ≤ x n + n) ∧ (y n ≤ j + 1 ∧ j ≤ y n + n)}
    · obtain ⟨hS, hx, hy⟩ := hn
      obtain ⟨t, ht, ht'⟩ := exists_half (one n hS) hx.1 hx.2
      obtain ⟨u, hu, hu'⟩ := exists_half (one n hS) hy.1 hy.2
      exact ⟨(t, u), fun _ => ⟨⟨ht, hu⟩, mem_interior_square.2 ⟨ht', hu'⟩⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose f hf using key
  refine Set.Finite.of_injOn (f := f) (fun n hn => (hf n hn).1) ?_
    ((finite_Icc _ _).prod (finite_Icc _ _))
  intro m hm n hn e
  by_contra hmn
  have h₁ := (hf m hm).2
  rw [e] at h₁
  exact Set.disjoint_left.1 (h.disjoint hm.1 hn.1 hmn) h₁ (hf n hn).2

/-- The point `(i + 1, j + 1)` lies in a tile that also contains points just left of it and below.
-/
theorem IsTiling.exists_cell (h : IsTiling S x y) (i j : ℤ) :
    ∃ n ∈ S, (x n < i + 1 ∧ (i : ℝ) + 1 ≤ x n + n) ∧ (y n < j + 1 ∧ (j : ℝ) + 1 ≤ y n + n) := by
  have pt : ∀ k : ℕ, ∃ n ∈ S,
      ((i : ℝ) + 1 - 1 / (k + 1), (j : ℝ) + 1 - 1 / (k + 1)) ∈ square x y n := fun k => by
    have := h.cover ▸ mem_univ ((i : ℝ) + 1 - 1 / (k + 1), (j : ℝ) + 1 - 1 / (k + 1))
    simpa only [mem_iUnion, exists_prop] using this
  choose f hS hf using pt
  have small : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩
  have near : ∀ k, f k ∈ {n ∈ S | (x n ≤ i + 1 ∧ i ≤ x n + n) ∧ (y n ≤ j + 1 ∧ j ≤ y n + n)} := by
    intro k
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_square.1 (hf k)
    simp only at h₁ h₂ h₃ h₄
    have := small k
    exact ⟨hS k, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have := (h.finite_near i j).to_subtype
  obtain ⟨⟨n, hn⟩, hinf⟩ := Finite.exists_infinite_fiber fun k => (⟨f k, near k⟩ : {n ∈ S | _})
  have often : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 / ((k : ℝ) + 1) < ε ∧ f k = n := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk, hNk⟩ := (Set.infinite_coe_iff.1 hinf).exists_gt N
    refine ⟨k, lt_of_le_of_lt ?_ hN, congrArg Subtype.val hk⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNk.le)
  have le : ∀ a b : ℝ, (∀ k : ℕ, f k = n → a - 1 / ((k : ℝ) + 1) ≤ b) → a ≤ b := by
    intro a b H
    by_contra! hab
    obtain ⟨k, hk, e⟩ := often (a - b) (by linarith)
    linarith [H k e]
  obtain ⟨k, -, hk⟩ := often 1 one_pos
  have hk' := mem_square.1 (hf k)
  rw [hk] at hk'
  obtain ⟨⟨h₁, -⟩, h₃, -⟩ := hk'
  simp only at h₁ h₃
  have := small k
  refine ⟨n, hn.1, ⟨by linarith, le _ _ fun l e => ?_⟩, by linarith, le _ _ fun l e => ?_⟩
  · have := (mem_square.1 (hf l)).1.2
    rwa [e] at this
  · have := (mem_square.1 (hf l)).2.2
    rwa [e] at this

/-- If `1, …, n` are connected and `n ≥ 2`, then `n` touches a smaller square. -/
theorem ConnectedBy.exists_lt {r : ℕ → ℕ → Prop} {n : ℕ} (h : ConnectedBy r n) (hn : 2 ≤ n) :
    ∃ m, 1 ≤ m ∧ m < n ∧ r n m := by
  have key : ∀ a, Relation.ReflTransGen
      (fun a b => a ∈ Icc 1 n ∧ b ∈ Icc 1 n ∧ r a b) a 1 → a = n → ∃ m, 1 ≤ m ∧ m < n ∧ r n m := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => intro e; omega
    | @head a b hab _ ih =>
      rintro rfl
      by_cases e : b = a
      · exact ih e
      · exact ⟨b, hab.2.1.1, lt_of_le_of_ne hab.2.1.2 e, hab.2.2⟩
  exact key n (h n ⟨by omega, le_rfl⟩ 1 ⟨le_rfl, by omega⟩) rfl

/-- Rounding down all coordinates gives a tiling at integer positions. The unit square is moved to
the cell `(512, 512)`. -/
theorem IsTiling.exists_tiling (h : IsTiling S x y) (hS : ∀ n ∈ Icc 1 K, n ∈ S)
    (hK : ∀ n ∈ Icc 1 K, ConnectedBy (Touch x y) n) :
    ∃ T : Tiling K, T.X 1 = 512 ∧ T.Y 1 = 512 := by
  have fl : ∀ (a b : ℝ) (n : ℕ), a ≤ b + n → ⌊a⌋ ≤ ⌊b⌋ + n := fun a b n hab => by
    have := Int.floor_mono hab
    rwa [Int.floor_add_natCast] at this
  refine ⟨⟨S, fun n => ⌊x n⌋ - ⌊x 1⌋ + 512, fun n => ⌊y n⌋ - ⌊y 1⌋ + 512, h.pos, ?_, ?_,
    fun n h₁ h₂ => hS n ⟨h₁, h₂⟩, ?_⟩, by simp, by simp⟩
  · intro m hm n hn hmn
    have fl' : ∀ (a b : ℝ) (n : ℕ), a + n ≤ b → ⌊a⌋ + n ≤ ⌊b⌋ := fun a b n hab => by
      have := Int.floor_mono hab
      rwa [Int.floor_add_natCast] at this
    rcases h.apart hm hn hmn with H | H | H | H <;> have := fl' _ _ _ H <;> omega
  · intro i j
    obtain ⟨n, hn, ⟨h₁, h₂⟩, h₃, h₄⟩ := h.exists_cell (i + ⌊x 1⌋ - 512) (j + ⌊y 1⌋ - 512)
    have low : ∀ (a : ℝ) (k : ℤ), a < k + 1 → ⌊a⌋ ≤ k := fun a k ha =>
      Int.lt_add_one_iff.1 (Int.floor_lt.2 (by exact_mod_cast ha))
    have up : ∀ (a : ℝ) (k : ℤ) (n : ℕ), (k : ℝ) + 1 ≤ a + n → k + 1 ≤ ⌊a⌋ + n := fun a k n ha => by
      rw [← Int.floor_add_natCast]
      exact Int.le_floor.2 (by exact_mod_cast ha)
    have := low _ _ h₁
    have := low _ _ h₃
    have := up _ _ _ h₂
    have := up _ _ _ h₄
    exact ⟨n, hn, by omega, by omega⟩
  · intro n h₁ h₂
    obtain ⟨m, hm, hmn, p, hp, hq⟩ := (hK n ⟨by omega, h₂⟩).exists_lt h₁
    rw [mem_square] at hp hq
    have := fl (x m) (x n) n (by linarith)
    have := fl (x n) (x m) m (by linarith)
    have := fl (y m) (y n) n (by linarith)
    have := fl (y n) (y m) m (by linarith)
    exact ⟨m, hm, hmn, by omega, by omega⟩

/-! ### Symmetry -/

/-- Reflection of the first coordinate that fixes the cells with first coordinate 512. -/
def Tiling.flip (T : Tiling K) : Tiling K where
  S := T.S
  X n := 1025 - T.X n - n
  Y := T.Y
  pos := T.pos
  apart m hm n hn h := by have := T.apart m hm n hn h; omega
  cover i j := by
    obtain ⟨n, hn, h₁, h₂⟩ := T.cover (1024 - i) j
    exact ⟨n, hn, by omega, h₂⟩
  mem := T.mem
  touch n h₁ h₂ := by
    obtain ⟨m, hm, hmn, h₃, h₄⟩ := T.touch n h₁ h₂
    exact ⟨m, hm, hmn, by omega, h₄⟩

/-- The state in which the squares of sides 1 and 2 are placed. -/
def start (y : ℕ) : State := ⟨2, [⟨2, 513, y⟩, ⟨1, 512, 512⟩], []⟩

/-- Two positions of the square of side 2 are enough. -/
theorem false_of_refuted (hK : 2 ≤ K) (h₀ : Refuted K (start 512)) (h₁ : Refuted K (start 513))
    (T : Tiling K) (hX : T.X 1 = 512) (hY : T.Y 1 = 512) : False := by
  have m₁ : ∀ T : Tiling K, 1 ∈ T.S := fun T => T.mem 1 le_rfl (by omega)
  have m₂ : ∀ T : Tiling K, 2 ∈ T.S := fun T => T.mem 2 (by omega) hK
  have a : ∀ T : Tiling K, T.X 1 = 512 → T.Y 1 = 512 → T.X 2 = 513 → T.Y 2 = 512 ∨ T.Y 2 = 513 →
      False := by
    intro T e₁ e₂ e₃ e₄
    have fits : ∀ y : ℕ, T.Y 2 = y → T.Fits (start y) := fun y hy =>
      { small := fun n h₁ h₂ => ⟨⟨1, 512, 512⟩, by simp [start], by
          simp only [start] at h₂ ⊢
          omega⟩
        sq := by simp [start, Tiling.Has, m₁, m₂, e₁, e₂, e₃, hy]
        cs := by simp [start] }
    rcases e₄ with e | e
    · exact h₀ T (fits 512 e)
    · exact h₁ T (fits 513 e)
  have b : ∀ T : Tiling K, T.X 1 = 512 → T.Y 1 = 512 → T.X 2 = 513 → 510 ≤ T.Y 2 → T.Y 2 ≤ 513 →
      False := by
    intro T e₁ e₂ e₃ h₁ h₂
    by_cases h : 512 ≤ T.Y 2
    · exact a T e₁ e₂ e₃ (by omega)
    · refine a T.swap.flip.swap e₁ ?_ e₃ ?_ <;> simp only [Tiling.swap, Tiling.flip] <;> omega
  have c : ∀ T : Tiling K, T.X 1 = 512 → T.Y 1 = 512 → T.X 2 = 513 ∨ T.X 2 = 510 → 510 ≤ T.Y 2 →
      T.Y 2 ≤ 513 → False := by
    intro T e₁ e₂ e₃ h₁ h₂
    rcases e₃ with e | e
    · exact b T e₁ e₂ e h₁ h₂
    · refine b T.flip ?_ e₂ ?_ h₁ h₂ <;> simp only [Tiling.flip] <;> omega
  obtain ⟨m, hm, hm', hx, hy⟩ := T.touch 2 le_rfl hK
  obtain rfl : m = 1 := by omega
  have := T.apart 1 (m₁ T) 2 (m₂ T) (by omega)
  by_cases h : T.X 2 = 513 ∨ T.X 2 = 510
  · exact c T hX hY h (by omega) (by omega)
  · exact c T.swap hY hX (by simp only [Tiling.swap]; omega) (by simp only [Tiling.swap]; omega)
      (by simp only [Tiling.swap]; omega)

end ConnectedSquares
