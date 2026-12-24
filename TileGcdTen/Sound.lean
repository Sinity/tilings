module

public import TileGcd.Nine
public import TileGcdTen.Search
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Why a successful search excludes the graphs

`Checked.sound` transfers the soundness of the search of `TileGcd.Graph` to the search `goTen`, and
`Checked.no_net` applies it to the first state.
-/

@[expose] public section

namespace TileGcdTen

open Finset TileGcd.Level TileGcd.Search

variable {p K : ℕ} {bat : Bool} {bt : ℕ × ℕ} {A : Finset (ℕ × ℕ)}

/-- The total side of the tiles is less than three times the side of the board. -/
def Short (bat : Bool) (bt : ℕ × ℕ) (A : Finset (ℕ × ℕ)) : Prop :=
  bat = true → ∑ e ∈ A.erase bt, ((e.2 : ℤ) - e.1) < 3 * ((bt.2 : ℤ) - bt.1)

lemma dist_eq (a b : ℕ) : (dist a b : ℤ) = |(b : ℤ) - a| := by
  change (((a - b) + (b - a) : ℕ) : ℤ) = _
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

/-- The law of the levels for a height that depends on the residue. -/
lemma law [Fact p.Prime] (N : Net p bat bt A) (g : ZMod p → ℤ) :
    ∑ e ∈ A, G (om bat bt e) (fun w : ℕ ↦ g w) e = 0 := by
  have h : ∀ e ∈ A, G (om bat bt e) (fun w : ℕ ↦ g w) e =
      ∑ ρ : ZMod p, g ρ *
        G (om bat bt e) (fun w : ℕ ↦ if (w : ZMod p) = ρ then (1 : ℤ) else 0) e := by
    intro e _
    have h1 (w : ℕ) : g w = ∑ ρ : ZMod p, g ρ * (if (w : ZMod p) = ρ then (1 : ℤ) else 0) := by
      simp
    simp only [G]
    rw [h1 e.1, h1 e.2, ← sum_sub_distrib, mul_sum, mul_sum]
    exact sum_congr rfl fun ρ _ ↦ by ring
  rw [sum_congr rfl h, sum_comm]
  exact sum_eq_zero fun ρ _ ↦ by rw [← mul_sum, N.real ρ, mul_zero]

/-- If all edges are found and the heights fit, then the tiles are long. -/
lemma not_fits [Fact p.Prime] (N : Net p true bt A) (hA : Short true bt A) {E : List (ℕ × ℕ)}
    {cls : List ℕ} {c : ℕ} {l : ℕ → ℕ} {t : ℕ → ZMod p} (L : Lev p cls c l t)
    (D : Edg true bt A E cls.length l) (hall : ∀ f ∈ A, ∃ e ∈ E, img l e = f) (h : List ℕ) :
    fits h E cls = false := by
  by_contra hf
  rw [Bool.not_eq_false, fits, Bool.and_eq_true, beq_iff, List.all_eq_true] at hf
  obtain ⟨h3, h1⟩ := hf
  obtain ⟨h01, hbt⟩ := D.bat rfl
  have hmem : bt ∈ A := hbt ▸ D.mem _ h01
  let g : ZMod p → ℤ := fun ρ ↦ ∑ x ∈ range c, if t x = ρ then (cl h x : ℤ) else 0
  have hg : ∀ i < cls.length, g (l i) = cl h (cl cls i) := by
    intro i hi
    have hc := L.clt i hi
    simp only [g]
    rw [sum_eq_single_of_mem _ (mem_range.mpr hc) fun x hx hne ↦ ?_, ite_eq_left (L.res i hi)]
    exact ite_eq_right fun hh ↦
      hne (L.tinj _ (mem_range.mp hx) _ hc (hh.trans (L.res i hi).symm))
  have habs : ∀ e ∈ E, |g ((img l e).2) - g ((img l e).1)| =
      dist (cl h (cl cls e.1)) (cl h (cl cls e.2)) := by
    intro e he
    obtain ⟨h1, h2⟩ := D.ord e he
    rw [dist_eq, ← hg _ h2, ← hg _ (h1.trans h2)]
    simp only [img, pr]
    rcases le_total (l e.1) (l e.2) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm]
  have hb : |g bt.2 - g bt.1| = 3 := by
    rw [← hbt, habs _ h01, h3]; rfl
  have ht : ∀ f ∈ A.erase bt, |g f.2 - g f.1| ≤ 1 := by
    intro f hf
    obtain ⟨hne, hf⟩ := mem_erase.mp hf
    obtain ⟨e, he, rfl⟩ := hall f hf
    rw [habs e he]
    have := h1 e he
    rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff, beq_iff] at this
    rcases this with ⟨h0, h1⟩ | h
    · exact absurd ((congrArg (img l) (Prod.ext h0 h1 : e = (0, 1))).trans hbt) hne
    · exact_mod_cast Nat.le_of_ble_eq_true h
  have hlaw := law N g
  rw [← add_sum_erase _ _ hmem] at hlaw
  have e1 : G (om true bt bt) (fun w : ℕ ↦ g w) bt =
      -(((bt.2 : ℤ) - bt.1) * (g bt.2 - g bt.1)) := by
    simp [G, om]
  have e2 : ∑ e ∈ A.erase bt, G (om true bt e) (fun w : ℕ ↦ g w) e =
      ∑ e ∈ A.erase bt, ((e.2 : ℤ) - e.1) * (g e.2 - g e.1) :=
    sum_congr rfl fun e he ↦ by simp [G, om, (mem_erase.mp he).1]
  rw [e1, e2] at hlaw
  have hpos (e : ℕ × ℕ) (he : e ∈ A) : (0 : ℤ) < (e.2 : ℤ) - e.1 := by
    have := N.lt e he
    omega
  have key : 3 * ((bt.2 : ℤ) - bt.1) ≤ ∑ e ∈ A.erase bt, ((e.2 : ℤ) - e.1) := calc
    _ = |((bt.2 : ℤ) - bt.1) * (g bt.2 - g bt.1)| := by
      rw [abs_mul, hb, abs_of_pos (hpos bt hmem), mul_comm]
    _ = |∑ e ∈ A.erase bt, ((e.2 : ℤ) - e.1) * (g e.2 - g e.1)| := by
      congr 1
      linarith
    _ ≤ ∑ e ∈ A.erase bt, |((e.2 : ℤ) - e.1) * (g e.2 - g e.1)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_le_sum fun e he ↦ by
      have h0 := hpos e (mem_of_mem_erase he)
      rw [abs_mul, abs_of_pos h0]
      exact mul_le_of_le_one_right h0.le (ht e he)
  exact absurd (hA rfl) (not_lt.mpr key)

/-- The test `heavy` excludes every graph. -/
lemma not_heavy [Fact p.Prime] (N : Net p bat bt A) (hK : #A ≤ K) (hA : Short bat bt A)
    {E : List (ℕ × ℕ)} {cls : List ℕ} {c : ℕ} {l : ℕ → ℕ} {t : ℕ → ZMod p} (L : Lev p cls c l t)
    (D : Edg bat bt A E cls.length l) : heavy K bat E cls = false := by
  by_contra hh
  rw [Bool.not_eq_false, heavy, Bool.and_eq_true, Bool.and_eq_true, beq_iff, Bool.or_eq_true] at hh
  obtain ⟨rfl, hlen, hf⟩ := hh
  have inj : Set.InjOn (img l) (E.toFinset : Set (ℕ × ℕ)) := fun e he f hf hh ↦
    img_inj L.inj (D.ord e (by simpa using he)) (D.ord f (by simpa using hf)) hh
  have himg : E.toFinset.image (img l) = A := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro f hf
      obtain ⟨e, he, rfl⟩ := mem_image.mp hf
      exact D.mem e (List.mem_toFinset.mp he)
    · rw [card_image_of_injOn inj, List.toFinset_card_of_nodup D.nd, hlen]
      exact hK
  have hall : ∀ f ∈ A, ∃ e ∈ E, img l e = f := by
    intro f hf
    rw [← himg] at hf
    obtain ⟨e, he, h⟩ := mem_image.mp hf
    exact ⟨e, List.mem_toFinset.mp he, h⟩
  simp [not_fits N hA L D hall] at hf

/-- One step of the search `goTen` is a step of the search `go`. -/
lemma goTen_succ {L : List State} {k : ℕ} {chk : Bool} {v u : ℕ} {E : List (ℕ × ℕ)} {cls : List ℕ}
    {c : ℕ} {s : Know} (h : goTen K bat L (k + 1) chk v u E cls c s = true) :
    ⟨v, u, E, cls, c, s⟩ ∈ L ∨ heavy K bat E cls = true ∨
      go K bat (fun v u E cls c s ↦ goTen K bat L k false v u E cls c s ||
        goTen K bat L k true v u E cls c s) 1 chk v u E cls c s = true := by
  have hc {a x y : Bool} : (cond a x y) = true ↔
      (a = true ∧ x = true) ∨ (a = false ∧ y = true) := by
    cases a <;> simp
  by_cases h1 : known L v u E cls c s = true
  · left
    rw [known, List.any_eq_true] at h1
    obtain ⟨a, ha, h1⟩ := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.2.2 ▸ ha
  by_cases h2 : heavy K bat E cls = true
  · exact Or.inr (Or.inl h2)
  right; right
  rw [Bool.not_eq_true] at h1 h2
  simp only [goTen, h1, h2, Bool.cond_false, Bool.false_or] at h
  simp only [go, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, hc] at h ⊢
  grind

/-- A search that succeeds excludes every graph that extends its state, if this holds for the states
that are left to other runs. -/
theorem goTen_sound [Fact p.Prime] (hp2 : p ≠ 2) (N : Net p bat bt A) (hK : #A ≤ K)
    (hA : Short bat bt A) {L : List State}
    (hL : ∀ a ∈ L, ∀ l t, ¬ Inv p bat bt A a.v a.u a.E a.cls a.c a.s l t) (k : ℕ) :
    ∀ (chk : Bool) (v u : ℕ) (E : List (ℕ × ℕ)) (cls : List ℕ) (c : ℕ) (s : Know),
      goTen K bat L k chk v u E cls c s = true → ∀ l t, ¬ Inv p bat bt A v u E cls c s l t := by
  induction k with
  | zero => intro chk v u E cls c s h; simp [goTen] at h
  | succ k ih =>
    intro chk v u E cls c s h l t I
    rcases goTen_succ h with h | h | h
    · exact hL _ h l t I
    · simp [not_heavy N hK hA I.lev I.edg] at h
    · refine go_sound hp2 N hK _ (fun v u E cls c s h ↦ ?_) 1 chk v u E cls c s h l t I
      rcases (Bool.or_eq_true _ _).mp h with h | h
      · exact ih _ _ _ _ _ _ _ h
      · exact ih _ _ _ _ _ _ _ h

/-- A checked state excludes every graph that extends it. -/
theorem Checked.sound [Fact p.Prime] (hp2 : p ≠ 2) (N : Net p bat bt A) (hK : #A ≤ K)
    (hA : Short bat bt A) {a : State} (h : Checked K bat a) :
    ∀ l t, ¬ Inv p bat bt A a.v a.u a.E a.cls a.c a.s l t := by
  induction h with
  | run L _ h ih => exact goTen_sound hp2 N hK hA ih 100 true _ _ _ _ _ _ h

end TileGcdTen
