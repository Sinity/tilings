module

public import SquareTilings.Quarter
public import SquareTilings.Bounds
import Mathlib.Tactic

/-!
# The plane: growth and laying the squares one at a time (Theorem 4)

Four quarter-planes that meet in a point form the plane. `exists_touch` finds a
next square that touches the island, `exists_order` lays all squares in this way,
and `perimeter_lower` compares areas.
-/

@[expose] public section

namespace SquareTilings
open Finset

/-- The integer square of side `n` at `(x, y)` contains the unit cell `(u, v)`. -/
def ZCovers (x y : ℤ) (n : ℕ) (u v : ℤ) : Prop := (x ≤ u ∧ u < x + n) ∧ (y ≤ v ∧ v < y + n)

/-- Two squares share a segment of positive length: a vertical one or a horizontal one. -/
def Touch (x y : ℤ) (a : ℕ) (x' y' : ℤ) (b : ℕ) : Prop :=
  ((x + a = x' ∨ x' + b = x) ∧ max y y' < min (y + a) (y' + b)) ∨
  ((y + a = y' ∨ y' + b = y) ∧ max x x' < min (x + a) (x' + b))

/-- The construction in the plane, with its stages. -/
theorem plane_stages : ∃ (x y : ℕ → ℤ) (M : ℕ) (U : ℕ → Finset ℕ), 1 ≤ M ∧
    (∀ u v, ∃! n, 1 ≤ n ∧ ZCovers (x n) (y n) n u v) ∧
    U 0 = ∅ ∧ (∀ j, U j ⊆ U (j + 1)) ∧
    (∀ j, ∀ n ∈ U j, 1 ≤ n ∧ n ≤ M * (2 ^ j) ^ 25 ∧
      -(board M j : ℤ) ≤ x n ∧ x n + n ≤ board M j ∧
      -(board M j : ℤ) ≤ y n ∧ y n + n ≤ board M j) ∧
    (∀ j n, 1 ≤ n → n ≤ (2 ^ j) ^ 24 → n ∈ U (j + 1)) ∧
    ∀ (j : ℕ) (u v : ℤ), -(board M j : ℤ) ≤ u → u < board M j → -(board M j : ℤ) ≤ v →
      v < board M j → ∃ n ∈ U j, ZCovers (x n) (y n) n u v := by
  obtain ⟨k, x, y, M, U, hM, hcov, h0, hU, hb, hall, hc⟩ := quarter_stages 4 (by norm_num)
  let q (u v : ℤ) : Fin 4 := if 0 ≤ u then (if 0 ≤ v then 0 else 3) else (if 0 ≤ v then 1 else 2)
  let a (u : ℤ) : ℕ := if 0 ≤ u then u.toNat else (-u - 1).toNat
  let X (n : ℕ) : ℤ := if k n = 0 ∨ k n = 3 then x n else -(x n : ℤ) - n
  let Y (n : ℕ) : ℤ := if k n = 0 ∨ k n = 1 then y n else -(y n : ℤ) - n
  have key (n : ℕ) (u v : ℤ) :
      ZCovers (X n) (Y n) n u v ↔ k n = q u v ∧ Covers (x n) (y n) n (a u) (a v) := by
    have hk : k n = 0 ∨ k n = 1 ∨ k n = 2 ∨ k n = 3 := by
      generalize k n = b
      fin_cases b <;> simp
    simp only [ZCovers, Covers, X, Y, q, a]
    rcases hk with hk | hk | hk | hk <;> by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;>
      simp [hk, hu, hv] <;> omega
  refine ⟨X, Y, M, U, hM, ?_, h0, hU, ?_, hall, ?_⟩
  · intro u v
    simp only [key]
    exact hcov _ _ _
  · intro j n hn
    have := hb j n hn
    refine ⟨this.1, this.2.1, ?_⟩
    simp only [X, Y]
    split <;> split <;> omega
  · intro j u v h1 h2 h3 h4
    have ha (w : ℤ) (h1 : -(board M j : ℤ) ≤ w) (h2 : w < board M j) : a w < board M j := by
      simp only [a]
      split <;> omega
    obtain ⟨n, hn, hk, hcn⟩ := hc j (q u v) (a u) (a v) (ha u h1 h2) (ha v h3 h4)
    exact ⟨n, hn, (key n u v).2 ⟨hk, hcn⟩⟩

/-- A property that passes between neighbours on a segment holds on all of it. -/
theorem line_connected {Q : ℤ → Prop} {a b : ℤ} (h : ∀ t, a ≤ t → t + 1 < b → (Q t ↔ Q (t + 1)))
    {u w : ℤ} (hu : a ≤ u) (hu' : u < b) (hw : a ≤ w) (hw' : w < b) (hQ : Q u) : Q w := by
  have key : ∀ t, a ≤ t → t < b → (Q a ↔ Q t) := by
    have aux : ∀ k : ℕ, a + k < b → (Q a ↔ Q (a + k)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro h'
        push_cast at h' ⊢
        rw [← add_assoc]
        exact (ih (by omega)).trans (h _ (by omega) (by omega))
    intro t ht ht'
    have := aux (t - a).toNat (by omega)
    rwa [show a + ((t - a).toNat : ℤ) = t by omega] at this
  exact (key w hw hw').1 ((key u hu hu').2 hQ)

/-- Some square not yet laid touches a laid one. -/
theorem exists_touch {x y : ℕ → ℤ} (huniq : ∀ u v, ∃! n, 1 ≤ n ∧ ZCovers (x n) (y n) n u v)
    {B : ℤ} {U A : Finset ℕ} (hU : ∀ n ∈ U, 1 ≤ n ∧ -B ≤ x n ∧ x n + n ≤ B ∧ -B ≤ y n ∧ y n + n ≤ B)
    (hc : ∀ u v, -B ≤ u → u < B → -B ≤ v → v < B → ∃ n ∈ U, ZCovers (x n) (y n) n u v)
    (hA : A.Nonempty) (hAU : A ⊆ U) (hne : ¬ U ⊆ A) :
    ∃ n ∈ U, n ∉ A ∧ ∃ m ∈ A, Touch (x n) (y n) n (x m) (y m) m := by
  by_contra! hno
  let Q (u v : ℤ) : Prop := ∃ m ∈ A, ZCovers (x m) (y m) m u v
  -- the square over a cell next to a laid cell is laid
  have move (u v u' v' : ℤ) (hu : -B ≤ u' ∧ u' < B) (hv : -B ≤ v' ∧ v' < B)
      (hadj : (v = v' ∧ (u' = u + 1 ∨ u = u' + 1)) ∨ (u = u' ∧ (v' = v + 1 ∨ v = v' + 1)))
      (hQ : Q u v) : Q u' v' := by
    obtain ⟨m, hm, hmc⟩ := hQ
    obtain ⟨n, hn, hnc⟩ := hc u' v' hu.1 hu.2 hv.1 hv.2
    by_cases hnA : n ∈ A
    · exact ⟨n, hnA, hnc⟩
    · exfalso
      have hmn : m ≠ n := fun h => hnA (h ▸ hm)
      have h1 : ¬ ZCovers (x m) (y m) m u' v' := fun h =>
        hmn ((huniq u' v').unique ⟨(hU m (hAU hm)).1, h⟩ ⟨(hU n hn).1, hnc⟩)
      have h2 : ¬ ZCovers (x n) (y n) n u v := fun h =>
        hmn ((huniq u v).unique ⟨(hU m (hAU hm)).1, hmc⟩ ⟨(hU n hn).1, h⟩)
      apply hno n hn hnA m hm
      unfold ZCovers at hmc hnc h1 h2
      unfold Touch
      rcases hadj with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
      · left; constructor <;> omega
      · left; constructor <;> omega
      · right; constructor <;> omega
      · right; constructor <;> omega
  obtain ⟨m, hm⟩ := hA
  have hm' := hU m (hAU hm)
  obtain ⟨n, hn, hnA⟩ := not_subset.mp hne
  have hn' := hU n hn
  have s1 : Q (x m) (y m) := ⟨m, hm, by unfold ZCovers; omega⟩
  have s2 : Q (x n) (y m) :=
    line_connected (Q := fun t => Q t (y m)) (a := -B) (b := B)
      (fun t h1 h2 => ⟨move _ _ _ _ (by omega) (by omega) (by omega),
        move _ _ _ _ (by omega) (by omega) (by omega)⟩)
      (by omega) (by omega) (by omega) (by omega) s1
  have s3 : Q (x n) (y n) :=
    line_connected (Q := fun t => Q (x n) t) (a := -B) (b := B)
      (fun t h1 h2 => ⟨move _ _ _ _ (by omega) (by omega) (by omega),
        move _ _ _ _ (by omega) (by omega) (by omega)⟩)
      (by omega) (by omega) (by omega) (by omega) s2
  obtain ⟨m', hm1, hm2⟩ := s3
  have : m' = n := (huniq (x n) (y n)).unique ⟨(hU m' (hAU hm1)).1, hm2⟩
    ⟨hn'.1, by unfold ZCovers; omega⟩
  exact hnA (this ▸ hm1)

/-- Lay the squares one at a time through a growing chain of finite connected stages. -/
theorem exists_order {T : ℕ → ℕ → Prop} (U : ℕ → Finset ℕ) (h0 : U 0 = ∅)
    (hU : ∀ j, U j ⊆ U (j + 1)) (hall : ∀ n, 1 ≤ n → ∃ j, n ∈ U j)
    (hpos : ∀ j, ∀ n ∈ U j, 1 ≤ n) (h1 : 1 ∈ U 1)
    (hT : ∀ j, ∀ A ⊆ U j, A.Nonempty → ¬ U j ⊆ A → ∃ n ∈ U j, n ∉ A ∧ ∃ m ∈ A, T n m) :
    ∃ σ : ℕ → ℕ, (∀ i, 1 ≤ σ i) ∧ Function.Injective σ ∧ (∀ n, 1 ≤ n → ∃ i, σ i = n) ∧
      (∀ i, 1 ≤ i → ∃ i' < i, T (σ i) (σ i')) ∧
      ∀ i, ∃ j, U j ⊆ (range (i + 1)).image σ ∧ (range (i + 1)).image σ ⊆ U (j + 1) := by
  classical
  have mono : ∀ i j, i ≤ j → U i ⊆ U j := fun i j => fun h => monotone_nat_of_le_succ hU h
  let I (A : Finset ℕ) : Prop := A.Nonempty ∧ ∃ j, U j ⊆ A ∧ A ⊆ U (j + 1)
  have step : ∀ A, I A → ∃ n, n ∉ A ∧ I (insert n A) ∧ ∃ m ∈ A, T n m := by
    rintro A ⟨hA, j, hj, hj'⟩
    have hex : ∃ l, ¬ U l ⊆ A := by
      obtain ⟨l, hl⟩ := hall (A.sup id + 1) (by omega)
      refine ⟨l, fun h => ?_⟩
      have := le_sup (f := id) (h hl)
      simp only [id] at this
      omega
    obtain ⟨l, hl, hmin⟩ : ∃ l, ¬ U l ⊆ A ∧ ∀ i < l, U i ⊆ A :=
      ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
    have hjl : j < l := by
      by_contra h
      exact hl ((mono l j (by omega)).trans hj)
    have hAl : A ⊆ U l := hj'.trans (mono _ _ hjl)
    obtain ⟨n, hn, hnA, hm⟩ := hT l A hAl hA hl
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    exact ⟨n, hnA, ⟨insert_nonempty _ _, l', (hmin l' (by omega)).trans (subset_insert _ _),
      insert_subset hn hAl⟩, hm⟩
  choose! g hg1 hg2 hg3 using step
  let A : ℕ → Finset ℕ := fun i => Nat.rec {1} (fun _ B => insert (g B) B) i
  have A1 (i : ℕ) : A (i + 1) = insert (g (A i)) (A i) := rfl
  have hA : ∀ i, I (A i) := by
    intro i
    induction i with
    | zero => exact ⟨singleton_nonempty 1, 0, by simp [h0], by simpa [A] using h1⟩
    | succ i ih => rw [A1]; exact hg2 _ ih
  let σ : ℕ → ℕ := fun i => Nat.casesOn i 1 fun i => g (A i)
  have σ1 (i : ℕ) : σ (i + 1) = g (A i) := rfl
  have im : ∀ i, (range (i + 1)).image σ = A i := by
    intro i
    induction i with
    | zero => simp [σ, A]
    | succ i ih => rw [range_add_one, image_insert, ih, σ1, A1]
  have inA (i i' : ℕ) (h : i' ≤ i) : σ i' ∈ A i := by
    rw [← im]; exact mem_image_of_mem _ (mem_range.mpr (by omega))
  have ne : ∀ i i', i' < i → σ i' ≠ σ i := by
    intro i i' h e
    obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    exact hg1 _ (hA i) (by rw [← σ1, ← e]; exact inA i i' (by omega))
  have inj : Function.Injective σ := by
    intro i i' e
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd e (ne _ _ h)
    · exact h
    · exact absurd e.symm (ne _ _ h)
  refine ⟨σ, ?_, inj, ?_, ?_, fun i => by rw [im]; exact (hA i).2⟩
  · intro i
    obtain ⟨-, j, -, hj⟩ := hA i
    exact hpos _ _ (hj (inA i i le_rfl))
  · intro n hn
    obtain ⟨l, hl⟩ := hall n hn
    obtain ⟨-, j, hj, hj'⟩ := hA (U l).card
    have hcard : (A (U l).card).card = (U l).card + 1 := by
      rw [← im, card_image_of_injective _ inj, card_range]
    have hlj : l ≤ j := by
      by_contra h
      have := card_le_card (hj'.trans (mono (j + 1) l (by omega)))
      omega
    have := hj (mono _ _ hlj hl)
    rw [← im] at this
    obtain ⟨i, -, hi⟩ := mem_image.mp this
    exact ⟨i, hi⟩
  · intro i hi
    obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    obtain ⟨m, hm, hTm⟩ := hg3 _ (hA i)
    rw [← im] at hm
    obtain ⟨i', hi', rfl⟩ := mem_image.mp hm
    exact ⟨i', mem_range.mp hi', hTm⟩

/-- **Theorem 4.** A tiling of the plane with one square of each side `1, 2, 3, …`
in which `1, …, n` lie in a square of side `O(n^(37/24))`. The squares can be laid
one at a time in the order `σ`, each after the first sharing a segment with an
earlier one, so that at every moment every laid side is `O(s^(25/24))` for every
side `s` not yet laid. -/
theorem plane : ∃ x y : ℕ → ℤ,
    (∀ u v, ∃! n, 1 ≤ n ∧ ZCovers (x n) (y n) n u v) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ (a b : ℤ) (W : ℕ),
      (W : ℝ) ≤ C * (n : ℝ) ^ ((37 : ℝ) / 24) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n → a ≤ x i ∧ x i + i ≤ a + W ∧ b ≤ y i ∧ y i + i ≤ b + W) ∧
    ∃ σ : ℕ → ℕ, (∀ i, 1 ≤ σ i) ∧ Function.Injective σ ∧ (∀ n, 1 ≤ n → ∃ i, σ i = n) ∧
      (∀ i, 1 ≤ i → ∃ i' < i, Touch (x (σ i)) (y (σ i)) (σ i) (x (σ i')) (y (σ i')) (σ i')) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i s : ℕ, 1 ≤ s → (∀ i' ≤ i, σ i' ≠ s) →
        ∀ i' ≤ i, (σ i' : ℝ) ≤ C * (s : ℝ) ^ ((25 : ℝ) / 24) := by
  classical
  obtain ⟨x, y, M, U, hM, huniq, h0, hU, hb, hall, hc⟩ := plane_stages
  refine ⟨x, y, huniq, ⟨2 * (M * 2 ^ 74), by positivity, ?_⟩, ?_⟩
  · intro n hn
    obtain ⟨j, h1, h2⟩ := stage_of n hn
    have h4 := board_growth (M := M) h2
    refine ⟨-(board M (j + 1) : ℤ), -(board M (j + 1) : ℤ), 2 * board M (j + 1), ?_, ?_⟩
    · push_cast
      linarith
    · intro i hi hin
      have := hb (j + 1) i (hall j i hi (hin.trans h1))
      push_cast
      omega
  · obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_order
      (T := fun n m => Touch (x n) (y n) n (x m) (y m) m) U h0 hU
      (fun n hn => by obtain ⟨j, hj, -⟩ := stage_of n hn; exact ⟨j + 1, hall j n hn hj⟩)
      (fun j n hn => (hb j n hn).1) (hall 0 1 le_rfl (by norm_num))
      (fun j A hA hA0 hne => exists_touch huniq (B := board M j)
        (fun n hn => ⟨(hb j n hn).1, (hb j n hn).2.2⟩) (hc j) hA0 hA hne)
    refine ⟨σ, s1, s2, s3, s4, M * 4 ^ 25, by positivity, ?_⟩
    intro i s hs hun i' hi'
    obtain ⟨j, hj, hj'⟩ := s5 i
    have hsj : s ∉ U j := by
      intro h
      obtain ⟨l, hl, e⟩ := mem_image.mp (hj h)
      exact hun l (Nat.lt_succ_iff.mp (mem_range.mp hl)) e
    have hle : σ i' ≤ M * (2 ^ (j + 1)) ^ 25 :=
      (hb (j + 1) _ (hj' (mem_image_of_mem _ (mem_range.mpr (by omega))))).2.1
    have hpow : (2 ^ (j + 1)) ^ 24 ≤ 4 ^ 24 * s := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h
        calc
          (2 ^ (0 + 1)) ^ 24 ≤ 4 ^ 24 * 1 := by norm_num
          _ ≤ _ := Nat.mul_le_mul_left _ hs
      · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        have h1 : (2 ^ l) ^ 24 ≤ s := by
          by_contra h'
          exact hsj (hall l s hs (by omega))
        have h2 : 2 ^ (l + 1 + 1) = 4 * 2 ^ l := by ring
        rw [h2, mul_pow]
        exact Nat.mul_le_mul_left _ h1
    have h1 := root_bound hpow 25
    push_cast at h1
    have hle' : (σ i' : ℝ) ≤ M * ((2 : ℝ) ^ (j + 1)) ^ 25 := by exact_mod_cast hle
    calc
      _ ≤ (M : ℝ) * ((2 : ℝ) ^ (j + 1)) ^ 25 := hle'
      _ ≤ M * (4 ^ 25 * (s : ℝ) ^ ((25 : ℝ) / 24)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
      _ = _ := by ring

/-- In every such tiling a rectangle that contains `1, …, n` has perimeter at least
`2 n^(3/2)`. -/
theorem perimeter_lower {x y : ℕ → ℤ} (h : ∀ u v, ∃! n, 1 ≤ n ∧ ZCovers (x n) (y n) n u v)
    (n : ℕ) (a b : ℤ) (w l : ℕ)
    (hin : ∀ i : ℕ, 1 ≤ i → i ≤ n → a ≤ x i ∧ x i + i ≤ a + w ∧ b ≤ y i ∧ y i + i ≤ b + l) :
    2 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * (w + l) := by
  classical
  let Q (i : ℕ) : Finset (ℤ × ℤ) := Ico (x i) (x i + i) ×ˢ Ico (y i) (y i + i)
  have memQ (i : ℕ) (p : ℤ × ℤ) : p ∈ Q i ↔ ZCovers (x i) (y i) i p.1 p.2 := by
    simp [Q, ZCovers]
  have hcard (i : ℕ) : (Q i).card = i ^ 2 := by simp [Q, sq]
  have hdis : ((Icc 1 n : Finset ℕ) : Set ℕ).PairwiseDisjoint Q := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun p hp hp' => hij ?_
    exact (h p.1 p.2).unique ⟨(mem_Icc.mp hi).1, (memQ i p).1 hp⟩
      ⟨(mem_Icc.mp hj).1, (memQ j p).1 hp'⟩
  have hsub : (Icc 1 n).biUnion Q ⊆ Ico a (a + w) ×ˢ Ico b (b + l) := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
    have h1 := hin i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    have h2 := (memQ i p).1 hpi
    unfold ZCovers at h2
    simp only [mem_product, mem_Ico]
    omega
  have h1 : ∑ i ∈ Icc 1 n, i ^ 2 ≤ w * l := by
    have := card_le_card hsub
    rw [card_biUnion hdis] at this
    simpa [hcard] using this
  have h3 : n ^ 3 ≤ (w + l) ^ 2 := by
    have e1 : 3 * (w * l) ≤ (w + l) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((w : ℤ) - l),
        Int.mul_nonneg (Int.natCast_nonneg w) (Int.natCast_nonneg l)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := cube_lt_sum_sq hn
      omega
  have h4 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ w + l := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).1 ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul (Nat.cast_nonneg n),
      show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast h3
  linarith

end SquareTilings
