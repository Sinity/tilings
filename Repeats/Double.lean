module

public import Repeats.Crossing
public import Repeats.Harmonic
public import Repeats.Rows
public import Repeats.Turns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The half-plane: squares of twice the radius

Deep in the half-plane, take a square of places of radius `r` whose triangles lie within `2 h` of
a corner at its centre (`Within`). Then the triangles of the square of radius `2 r` lie within
`2 · 4 ^ (3 J) h`, for a constant `J` (`within_double`).

Rows and columns of places are chains of triangles that touch, and in a square that is far from
the edge they have different triangles. So among many rows that start near a point, two neighbours
stay near it (`exists_lines`). We use this three times: for the rows through the small square, for
the columns that meet one of these rows, and for the rows that meet one of these columns. This
gives a frame of width two around the large square, and the maximum principle does the rest.
-/

@[expose] public section

namespace Repeats
namespace Tiling
namespace HalfPlane
variable {ι : Type*} {T : Tiling ι} (H : T.HalfPlane)

/-- **Two neighbouring rows, or columns, that stay near a point.** The lines are `t ↦ ϕ s t`. -/
theorem exists_lines (ϕ : ℤ → ℤ → ℤ × ℤ) (hϕ : (∀ s t, ϕ s t = (t, s)) ∨ ∀ s t, ϕ s t = (s, t))
    (c : ℝ × ℝ) {x₀ y₀ : ℤ} {N : ℕ} (deep : ∀ y, |y - y₀| ≤ 3 * N → 3 ≤ H.depth y) {s₁ t₁ : ℤ}
    {n L J h : ℕ} (hh : 2 ≤ h)
    (inbox : ∀ s t, s₁ ≤ s → s < s₁ + 2 * n → t₁ ≤ t → t ≤ t₁ + L → ϕ s t ∈ box x₀ y₀ N)
    (near : ∀ s, s₁ ≤ s → s < s₁ + 2 * n → ∃ t, t₁ ≤ t ∧ t ≤ t₁ + L ∧
      ∃ z, T.Mem (H.pos (ϕ s t).1 (ϕ s t).2).tile z ∧ size (z - c) ≤ 2 * h)
    (hn : 1922 ≤ n) (hJ : 3844 * (L + 1) < J * n) :
    ∃ s, s₁ ≤ s ∧ s + 1 < s₁ + 2 * n ∧ ∀ t, t₁ ≤ t → t ≤ t₁ + L → ∀ z,
      T.Mem (H.pos (ϕ s t).1 (ϕ s t).2).tile z ∨
        T.Mem (H.pos (ϕ (s + 1) t).1 (ϕ (s + 1) t).2).tile z →
          size (z - c) < 2 * (4 ^ J * h : ℕ) := by
  have dp : ∀ s t, s₁ ≤ s → s < s₁ + 2 * n → t₁ ≤ t → t ≤ t₁ + L →
      (x₀ - N ≤ (ϕ s t).1 ∧ (ϕ s t).1 ≤ x₀ + N) ∧ y₀ - N ≤ (ϕ s t).2 ∧ (ϕ s t).2 ≤ y₀ + N := by
    intro s t h₁ h₂ h₃ h₄
    have := inbox s t h₁ h₂ h₃ h₄
    simpa only [box, Finset.mem_product, Finset.mem_Icc] using this
  have d₃ : ∀ y, y₀ - N ≤ y → y ≤ y₀ + N → 3 ≤ H.depth y := fun y h₁ h₂ =>
    deep y (abs_le.2 ⟨by omega, by omega⟩)
  have inj : ∀ s s' k k', s₁ ≤ s → s < s₁ + 2 * n → s₁ ≤ s' → s' < s₁ + 2 * n → k ≤ L → k' ≤ L →
      (H.pos (ϕ s (t₁ + k)).1 (ϕ s (t₁ + k)).2).tile =
        (H.pos (ϕ s' (t₁ + k')).1 (ϕ s' (t₁ + k')).2).tile → s = s' ∧ k = k' := by
    intro s s' k k' a₁ a₂ b₁ b₂ hk hk' e
    obtain ⟨p₁, p₂⟩ := dp s (t₁ + k) a₁ a₂ (by omega) (by omega)
    obtain ⟨p₁', p₂'⟩ := dp s' (t₁ + k') b₁ b₂ (by omega) (by omega)
    have eq := H.tile_injective_of_near (N := 2 * N) (abs_le.2 ⟨by omega, by omega⟩)
      (abs_le.2 ⟨by omega, by omega⟩)
      (fun y hy => deep y (by rw [abs_le] at hy ⊢; omega)) e
    rcases hϕ with f | f <;> rw [f, f] at eq <;> omega
  have touch : ∀ s, s₁ ≤ s → s < s₁ + 2 * n → ∀ k < L,
      ∃ z, T.Mem (H.pos (ϕ s (t₁ + k)).1 (ϕ s (t₁ + k)).2).tile z ∧
        T.Mem (H.pos (ϕ s (t₁ + (k + 1 : ℕ))).1 (ϕ s (t₁ + (k + 1 : ℕ))).2).tile z := by
    intro s a₁ a₂ k hk
    obtain ⟨-, p₂⟩ := dp s (t₁ + k) a₁ a₂ (by omega) (by omega)
    rcases hϕ with f | f
    · simp only [f]
      refine ⟨_, mem_pt _, ?_⟩
      rw [Nat.cast_succ, ← add_assoc]
      exact H.mem_pt_right _ _
    · simp only [f] at p₂ ⊢
      refine ⟨(H.pos (s - 1) (t₁ + k + 1)).pt,
        H.mem_pt_up (by have := d₃ _ p₂.1 p₂.2; omega) s, ?_⟩
      have := H.mem_pt_right (s - 1) (t₁ + k + 1)
      rw [sub_add_cancel] at this
      rw [Nat.cast_succ, ← add_assoc]
      exact this
  have grid : ∀ s, s₁ ≤ s → s < s₁ + 2 * n → ∀ k ≤ L,
      ∀ g ∈ T.gridPts (H.pos (ϕ s (t₁ + k)).1 (ϕ s (t₁ + k)).2).tile,
        (3 : ℝ) • (g - (H.pos x₀ y₀).pt) ∈ lattice := by
    intro s a₁ a₂ k hk g hg
    obtain ⟨-, p₂⟩ := dp s (t₁ + k) a₁ a₂ (by omega) (by omega)
    exact H.three_smul_sub_mem (by have := d₃ _ p₂.1 p₂.2; omega)
      (by have := d₃ y₀ (by omega) (by omega); omega) hg
  have near' : ∀ s, s₁ ≤ s → s < s₁ + 2 * n → ∃ k ≤ L, ∃ z,
      T.Mem (H.pos (ϕ s (t₁ + k)).1 (ϕ s (t₁ + k)).2).tile z ∧ size (z - c) ≤ 2 * h := by
    intro s a₁ a₂
    obtain ⟨t, ht, ht', z, hz, le⟩ := near s a₁ a₂
    obtain ⟨k, rfl⟩ := Int.le.dest ht
    exact ⟨k, by omega, z, hz, le⟩
  obtain ⟨s, h₁, h₂, good⟩ := exists_pair (T := T)
    (fun s k => (H.pos (ϕ s (t₁ + k)).1 (ϕ s (t₁ + k)).2).tile) c (H.pos x₀ y₀).pt hh inj touch
    grid near' hn hJ
  refine ⟨s, h₁, h₂, fun t ht ht' z hz => ?_⟩
  obtain ⟨k, rfl⟩ := Int.le.dest ht
  exact good k (by omega) z hz

/-- The triangles at the places of the square of radius `r` around `(x, y)` lie within `2 h` of
the corner of the flag at `(x, y)`. -/
def Within (x y : ℤ) (r h : ℕ) : Prop :=
  ∀ q ∈ box x y r, ∀ z, T.Mem (H.pos q.1 q.2).tile z → size (z - (H.pos x y).pt) ≤ 2 * h

variable {H} in
theorem Within.mono {x y : ℤ} {r r' h h' : ℕ} (w : H.Within x y r h) (hr : r' ≤ r) (hh : h ≤ h') :
    H.Within x y r' h' := fun q hq z hz =>
  (w q (box_subset hr hq) z hz).trans (by exact_mod_cast Nat.mul_le_mul_left 2 hh)

/-- **Twice the radius.** -/
theorem within_double {x₀ y₀ : ℤ} {r h J : ℕ} (hr : 3844 ≤ r) (hJ : 50000 ≤ J) (hh : 2 ≤ h)
    (deep : ∀ y, |y - y₀| ≤ 9 * r → 3 ≤ H.depth y) (near : H.Within x₀ y₀ r h) :
    H.Within x₀ y₀ (2 * r) (4 ^ (3 * J) * h) := by
  unfold Within at near ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = (H.pos x₀ y₀).pt := ⟨_, rfl⟩
  rw [← hc] at near ⊢
  obtain ⟨n, hn⟩ : ∃ n, n = r / 2 := ⟨_, rfl⟩
  have hn' : 1922 ≤ n := by omega
  have hJ' : 3844 * (6 * r + 1) < J * n :=
    lt_of_lt_of_le (by omega : 3844 * (6 * r + 1) < 50000 * n) (Nat.mul_le_mul_right _ hJ)
  have one : 1 ≤ 4 ^ J := Nat.one_le_pow _ _ (by norm_num)
  have deep' : ∀ y, |y - y₀| ≤ 3 * (3 * r : ℕ) → 3 ≤ H.depth y := fun y hy =>
    deep y (by push_cast at hy; omega)
  have mem : ∀ x y : ℤ, x₀ - 3 * r ≤ x → x ≤ x₀ + 3 * r → y₀ - 3 * r ≤ y → y ≤ y₀ + 3 * r →
      (x, y) ∈ box x₀ y₀ (3 * r) := fun x y h₁ h₂ h₃ h₄ =>
    Finset.mk_mem_product (Finset.mem_Icc.2 ⟨by push_cast; omega, by push_cast; omega⟩)
      (Finset.mem_Icc.2 ⟨by push_cast; omega, by push_cast; omega⟩)
  have small : ∀ x y : ℤ, x₀ - r ≤ x → x ≤ x₀ + r → y₀ - r ≤ y → y ≤ y₀ + r →
      (x, y) ∈ box x₀ y₀ r := fun x y h₁ h₂ h₃ h₄ =>
    Finset.mk_mem_product (Finset.mem_Icc.2 ⟨h₁, h₂⟩) (Finset.mem_Icc.2 ⟨h₃, h₄⟩)
  obtain ⟨h₁, e₁⟩ : ∃ h₁, h₁ = 4 ^ J * h := ⟨_, rfl⟩
  obtain ⟨h₂, e₂⟩ : ∃ h₂, h₂ = 4 ^ J * h₁ := ⟨_, rfl⟩
  obtain ⟨h₃, e₃⟩ : ∃ h₃, h₃ = 4 ^ J * h₂ := ⟨_, rfl⟩
  have hh₁ : 2 ≤ h₁ := e₁ ▸ hh.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hh₂ : 2 ≤ h₂ := e₂ ▸ hh₁.trans (Nat.le_mul_of_pos_left _ (by omega))
  have le₂₃ : (2 : ℝ) * h₂ ≤ 2 * h₃ := by
    have : h₂ ≤ h₃ := e₃ ▸ Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast Nat.mul_le_mul_left 2 this
  -- a row through the small square
  obtain ⟨y₁, a₁, a₂, row₁⟩ := H.exists_lines (fun s t => (t, s)) (Or.inl fun _ _ => rfl) c deep'
    (s₁ := y₀ - r) (t₁ := x₀ - 3 * r) (n := n) (L := 6 * r) (J := J) hh
    (fun s t b₁ b₂ b₃ b₄ => mem t s (by omega) (by omega) (by omega) (by omega))
    (fun s b₁ b₂ => ⟨x₀, by omega, by omega, _, mem_pt _,
      near (x₀, s) (small _ _ (by omega) (by omega) (by omega) (by omega)) _ (mem_pt _)⟩) hn' hJ'
  rw [← e₁] at row₁
  -- two columns on the left and two on the right that meet this row
  have cols : ∀ s₁ : ℤ, x₀ - 3 * r ≤ s₁ → s₁ + 2 * n ≤ x₀ + 3 * r + 1 →
      ∃ x, s₁ ≤ x ∧ x + 1 < s₁ + 2 * n ∧ ∀ t, y₀ - 3 * r ≤ t → t ≤ y₀ + 3 * r → ∀ z,
        T.Mem (H.pos x t).tile z ∨ T.Mem (H.pos (x + 1) t).tile z → size (z - c) < 2 * h₂ := by
    intro s₁ b₁ b₂
    obtain ⟨x, c₁, c₂, col⟩ := H.exists_lines (fun s t => (s, t)) (Or.inr fun _ _ => rfl) c deep'
      (s₁ := s₁) (t₁ := y₀ - 3 * r) (n := n) (L := 6 * r) (J := J) hh₁
      (fun s t d₁ d₂ d₃ d₄ => mem s t (by omega) (by omega) (by omega) (by omega))
      (fun s d₁ d₂ => ⟨y₁, by omega, by omega, _, mem_pt _,
        (row₁ s (by omega) (by omega) _ (Or.inl (mem_pt _))).le⟩) hn' hJ'
    rw [← e₂] at col
    exact ⟨x, c₁, c₂, fun t d₁ d₂ => col t d₁ (by omega)⟩
  obtain ⟨x₃, a₃, a₄, colL⟩ := cols (x₀ - 3 * r) le_rfl (by omega)
  obtain ⟨x₄, a₅, a₆, colR⟩ := cols (x₀ + 2 * r + 1) (by omega) (by omega)
  -- two rows below and two above that meet the first of these columns
  have rows : ∀ s₁ : ℤ, y₀ - 3 * r ≤ s₁ → s₁ + 2 * n ≤ y₀ + 3 * r + 1 →
      ∃ y, s₁ ≤ y ∧ y + 1 < s₁ + 2 * n ∧ ∀ t, x₀ - 3 * r ≤ t → t ≤ x₀ + 3 * r → ∀ z,
        T.Mem (H.pos t y).tile z ∨ T.Mem (H.pos t (y + 1)).tile z → size (z - c) < 2 * h₃ := by
    intro s₁ b₁ b₂
    obtain ⟨y, c₁, c₂, row⟩ := H.exists_lines (fun s t => (t, s)) (Or.inl fun _ _ => rfl) c deep'
      (s₁ := s₁) (t₁ := x₀ - 3 * r) (n := n) (L := 6 * r) (J := J) hh₂
      (fun s t d₁ d₂ d₃ d₄ => mem t s (by omega) (by omega) (by omega) (by omega))
      (fun s d₁ d₂ => ⟨x₃, by omega, by omega, _, mem_pt _,
        (colL s (by omega) (by omega) _ (Or.inl (mem_pt _))).le⟩) hn' hJ'
    rw [← e₃] at row
    exact ⟨y, c₁, c₂, fun t d₁ d₂ => row t d₁ (by omega)⟩
  obtain ⟨y₃, a₇, a₈, rowB⟩ := rows (y₀ - 3 * r) le_rfl (by omega)
  obtain ⟨y₄, a₉, a₁₀, rowT⟩ := rows (y₀ + 2 * r + 1) (by omega) (by omega)
  -- the rectangle between them
  obtain ⟨D, hD⟩ : ∃ D, D = Finset.Icc (x₃ + 2) (x₄ - 1) ×ˢ Finset.Icc (y₃ + 2) (y₄ - 1) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = Finset.Icc x₃ (x₄ + 1) ×ˢ Finset.Icc y₃ (y₄ + 1) := ⟨_, rfl⟩
  have memD : ∀ a b : ℤ, (a, b) ∈ D ↔ (x₃ + 2 ≤ a ∧ a ≤ x₄ - 1) ∧ y₃ + 2 ≤ b ∧ b ≤ y₄ - 1 :=
    fun a b => by rw [hD]; simp only [Finset.mem_product, Finset.mem_Icc]
  have memD' : ∀ a b : ℤ, (a, b) ∈ D' ↔ (x₃ ≤ a ∧ a ≤ x₄ + 1) ∧ y₃ ≤ b ∧ b ≤ y₄ + 1 :=
    fun a b => by rw [hD']; simp only [Finset.mem_product, Finset.mem_Icc]
  have frame : ∀ q ∈ D', q ∉ D → ∀ z, T.Mem (H.pos q.1 q.2).tile z → size (z - c) ≤ 2 * h₃ := by
    rintro ⟨a, b⟩ hq hq' z hz
    rw [memD'] at hq
    rw [memD] at hq'
    have cases : (a = x₃ ∨ a = x₃ + 1 ∨ a = x₄ ∨ a = x₄ + 1) ∨
        b = y₃ ∨ b = y₃ + 1 ∨ b = y₄ ∨ b = y₄ + 1 := by omega
    rcases cases with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl
    · exact (colL b (by omega) (by omega) z (Or.inl hz)).le.trans le₂₃
    · exact (colL b (by omega) (by omega) z (Or.inr hz)).le.trans le₂₃
    · exact (colR b (by omega) (by omega) z (Or.inl hz)).le.trans le₂₃
    · exact (colR b (by omega) (by omega) z (Or.inr hz)).le.trans le₂₃
    · exact (rowB a (by omega) (by omega) z (Or.inl hz)).le
    · exact (rowB a (by omega) (by omega) z (Or.inr hz)).le
    · exact (rowT a (by omega) (by omega) z (Or.inl hz)).le
    · exact (rowT a (by omega) (by omega) z (Or.inr hz)).le
  have nb : ∀ q ∈ D,
      (q.1 - 1, q.2 - 1) ∈ D' ∧ (q.1 + 2, q.2 - 1) ∈ D' ∧ (q.1 - 1, q.2 + 2) ∈ D' := by
    rintro ⟨a, b⟩ hq
    rw [memD] at hq
    simp only [memD']
    omega
  have deepD : ∀ q ∈ D, 1 ≤ H.depth (q.2 - 1) ∧ 1 ≤ H.depth q.2 ∧ 1 ≤ H.depth (q.2 + 1) := by
    rintro ⟨a, b⟩ hq
    rw [memD] at hq
    have d₁ := deep (b - 1) (abs_le.2 ⟨by omega, by omega⟩)
    have d₂ := deep b (abs_le.2 ⟨by omega, by omega⟩)
    have d₃ := deep (b + 1) (abs_le.2 ⟨by omega, by omega⟩)
    exact ⟨le_trans (by norm_num) d₁, le_trans (by norm_num) d₂, le_trans (by norm_num) d₃⟩
  rintro ⟨x, y⟩ hq z hz
  have hz : T.Mem (H.pos x y).tile z := hz
  simp only [box, Finset.mem_product, Finset.mem_Icc] at hq
  push_cast at hq
  have s₁ : ∀ p : ℝ × ℝ, |p.1 - c.1| ≤ size (p - c) := fun p => le_max_left _ _
  have s₂ : ∀ p : ℝ × ℝ, |p.2 - c.2| ≤ size (p - c) := fun p => le_max_right _ _
  have key : ∀ α β : ℝ, (∀ p : ℝ × ℝ, α * p.1 + β * p.2 - (α * c.1 + β * c.2) ≤ size (p - c)) →
      α * z.1 + β * z.2 ≤ α * c.1 + β * c.2 + 2 * h₃ := by
    intro α β le
    refine H.height_le_of_mem_tile nb deepD α β (fun q hq hq' => ?_) ((memD' _ _).2 (by omega))
      ((memD' _ _).2 (by omega)) ((memD' _ _).2 (by omega))
      (by have := deep y (abs_le.2 ⟨by omega, by omega⟩); omega)
      (by have := deep (y - 1) (abs_le.2 ⟨by omega, by omega⟩); omega) hz
    linarith [frame q hq hq' _ (mem_pt _), le (H.pos q.1 q.2).pt]
  have k₁ := key 1 0 fun p => by linarith [s₁ p, le_abs_self (p.1 - c.1)]
  have k₂ := key (-1) 0 fun p => by linarith [s₁ p, neg_abs_le (p.1 - c.1)]
  have k₃ := key 0 1 fun p => by linarith [s₂ p, le_abs_self (p.2 - c.2)]
  have k₄ := key 0 (-1) fun p => by linarith [s₂ p, neg_abs_le (p.2 - c.2)]
  have e : 4 ^ (3 * J) * h = h₃ := by
    rw [e₃, e₂, e₁]
    ring
  rw [e]
  show max |z.1 - c.1| |z.2 - c.2| ≤ 2 * (h₃ : ℝ)
  exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)

end HalfPlane
end Tiling
end Repeats
