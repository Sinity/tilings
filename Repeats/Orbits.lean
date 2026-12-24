module

public import Repeats.Adjacent
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-!
# Cylinder or half-plane

The translations `P` and `Q` of the flags commute outside a finite set. We look at the infinite
orbits of `P`. If there are finitely many, `Q` permutes their ends, so on each end some power of `Q`
is a power of `P`; this is the structure of a cylinder. If there are infinitely many, then we find
an orbit whose translates under `Q` or under `Q⁻¹` never meet the finite set. They form a half-plane
of the lattice in which no flag occurs twice (`Tiling.halfPlane_or_cylinder`).

This replaces the developing map in the paper.
-/

@[expose] public section

namespace Repeats

/-! ### Two permutations that nearly commute -/

section Commute
variable {X : Type*} {P R : Equiv.Perm X} {C : X → Prop} {x : X}

/-- If the orbit of `x` under `P` stays where `P` and `R` commute, `R` maps it to an orbit. -/
theorem orbit_step (comm : ∀ x, C x → P (R x) = R (P x)) (h : ∀ m : ℤ, C ((P ^ m) x)) (m : ℤ) :
    R ((P ^ m) x) = (P ^ m) (R x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ∀ y : X, (P ^ ((m : ℤ) + 1)) y = P ((P ^ (m : ℤ)) y) := fun y => by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
    rw [e, e, ← comm _ (h m), ih]
  | pred m ih =>
    have e : ∀ y : X, (P ^ (-(m : ℤ))) y = P ((P ^ (-(m : ℤ) - 1)) y) := fun y => by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; ring
    have h' := comm _ (h (-(m : ℤ) - 1))
    rw [← e, ih, e] at h'
    exact P.injective h'

theorem orbit_steps (comm : ∀ x, C x → P (R x) = R (P x)) {n : ℕ}
    (h : ∀ k < n, ∀ m : ℤ, C ((P ^ m) ((R ^ k) x))) (m : ℤ) :
    (R ^ n) ((P ^ m) x) = (P ^ m) ((R ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih fun k hk => h k (by omega),
      orbit_step comm (h n (by omega))]

/-- The orbit of `x` is infinite. -/
def Inf (P : Equiv.Perm X) (x : X) : Prop := ∀ m : ℤ, (P ^ m) x = x → m = 0

theorem Inf.zpow (h : Inf P x) (k : ℤ) : Inf P ((P ^ k) x) := by
  intro m hm
  refine h m ((P ^ k).injective ?_)
  rwa [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply]

theorem Inf.injective (h : Inf P x) : Function.Injective fun m : ℤ => (P ^ m) x := by
  intro m m' e
  have : (P ^ (m - m')) x = x := by
    apply (P ^ m').injective
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
    exact e
  linarith [h _ this]

theorem Inf.inv (h : Inf P x) : Inf P⁻¹ x := fun m hm => by
  rw [inv_zpow'] at hm
  linarith [h _ hm]

theorem exists_period (h : ¬Inf P x) : ∃ N : ℕ, 0 < N ∧ (P ^ N) x = x := by
  simp only [Inf, not_forall] at h
  obtain ⟨m, hm, h0⟩ := h
  refine ⟨m.natAbs, by omega, ?_⟩
  rcases Int.natAbs_eq m with e | e
  · rw [e, zpow_natCast] at hm; exact hm
  · rw [e, zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq] at hm; exact hm.symm

/-- A finite orbit. -/
theorem finite_orbit (h : ¬Inf P x) : (Set.range fun m : ℤ => (P ^ m) x).Finite := by
  obtain ⟨N, hN, e⟩ := exists_period h
  refine ((Set.finite_Ico (0 : ℤ) N).image fun m => (P ^ m) x).subset ?_
  rintro _ ⟨m, rfl⟩
  refine ⟨m % N, ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩
  have e' : ∀ k : ℤ, (P ^ ((N : ℤ) * k)) x = x := fun k => by
    rw [zpow_mul]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by rwa [zpow_natCast]) k
  change (P ^ (m % N)) x = (P ^ m) x
  conv_rhs => rw [← Int.emod_add_mul_ediv m N, zpow_add, Equiv.Perm.mul_apply, e']

/-- Far out on an infinite orbit we are outside every finite set. -/
theorem Inf.eventually (h : Inf P x) {S : Set X} (hS : S.Finite) :
    ∃ M : ℤ, ∀ m ≥ M, (P ^ m) x ∉ S := by
  have fin : ((fun m : ℤ => (P ^ m) x) ⁻¹' S).Finite := hS.preimage h.injective.injOn
  obtain ⟨M, hM⟩ := fin.bddAbove
  exact ⟨M + 1, fun m hm hmem => by have := hM hmem; omega⟩

/-- If there are finitely many infinite orbits, then on the end of each of them a power of `R` is a
power of `P`. -/
theorem exists_end_period (comm : ∀ x, C x → P (R x) = R (P x)) (fin : {x | ¬C x}.Finite)
    {Z : Set X} (hZ : Z.Finite) (cover : ∀ x, Inf P x → ∃ z ∈ Z, ∃ m : ℤ, x = (P ^ m) z)
    (hx : Inf P x) :
    ∃ N : ℕ, 0 < N ∧ ∃ l M : ℤ, ∀ m ≥ M, (R ^ N) ((P ^ m) x) = (P ^ (m + l)) x := by
  -- `R` maps the end of an infinite orbit to the end of an infinite orbit
  have step : ∀ y, Inf P y → ∃ z ∈ Z, ∃ l M : ℤ, ∀ m ≥ M, R ((P ^ m) y) = (P ^ (m + l)) z := by
    intro y hy
    obtain ⟨M, hM⟩ := hy.eventually fin
    have h₁ : ∀ k : ℕ, R ((P ^ (M + k)) y) = (P ^ k) (R ((P ^ M) y)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hC : C ((P ^ (M + k)) y) := not_not.1 (hM _ (by omega))
        have e : (P ^ (M + (k + 1 : ℕ))) y = P ((P ^ (M + k)) y) := by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; push_cast; ring
        rw [e, ← comm _ hC, ih, pow_succ', Equiv.Perm.mul_apply]
    have hy' : Inf P (R ((P ^ M) y)) := by
      by_contra h
      obtain ⟨N, hN, e⟩ := exists_period h
      rw [← h₁ N] at e
      have := hy.injective (R.injective e)
      omega
    obtain ⟨z, hz, l, hl⟩ := cover _ hy'
    refine ⟨z, hz, l - M, M, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Int.le.dest hm
    rw [h₁, hl, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2; ring
  have infZ : ∀ {z : X} {l M : ℤ} {y : X}, Inf P y → (∀ m ≥ M, R ((P ^ m) y) = (P ^ (m + l)) z) →
      Inf P z := by
    intro z l M y hy h
    by_contra hz
    obtain ⟨N, hN, e⟩ := exists_period hz
    have h₁ := h M le_rfl
    have h₂ := h (M + N) (by omega)
    rw [show M + N + l = M + l + N by ring, zpow_add P (M + l), Equiv.Perm.mul_apply, zpow_natCast,
      e, ← h₁] at h₂
    have := hy.injective (R.injective h₂)
    omega
  have steps : ∀ n : ℕ, ∃ z ∈ Z, Inf P z ∧ ∃ l M : ℤ, ∀ m ≥ M,
      (R ^ (n + 1)) ((P ^ m) x) = (P ^ (m + l)) z := by
    intro n
    induction n with
    | zero =>
      obtain ⟨z, hz, l, M, h⟩ := step x hx
      exact ⟨z, hz, infZ hx h, l, M, fun m hm => by rw [zero_add, pow_one, h m hm]⟩
    | succ n ih =>
      obtain ⟨z, hz, hi, l, M, h⟩ := ih
      obtain ⟨z', hz', l', M', h'⟩ := step z hi
      refine ⟨z', hz', infZ hi h', l + l', max M (M' - l), fun m hm => ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, h m (by omega), h' _ (by omega), add_assoc]
  choose z hz hi l M h using steps
  have : Finite Z := hZ
  obtain ⟨n, n', hne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n => (⟨z n, hz n⟩ : Z)
  simp only [Subtype.mk.injEq] at e
  wlog hlt : n < n' generalizing n n'
  · exact this n' n hne.symm e.symm (by omega)
  refine ⟨n' - n, by omega, l n' - l n, max (M n') (M n - (l n' - l n)), fun m hm => ?_⟩
  apply (R ^ (n + 1)).injective
  rw [← Equiv.Perm.mul_apply, ← pow_add, show n + 1 + (n' - n) = n' + 1 by omega, h n' m (by omega),
    h n _ (by omega), e]
  congr 2; ring

end Commute

namespace Tiling
open Flags
variable {ι : Type*} {T : Tiling ι}

/-- The translation `P` of the flags. -/
noncomputable def P (T : Tiling ι) : Equiv.Perm T.Flags := T.s⁻¹ * T.r

/-- The translation `Q` of the flags. -/
noncomputable def Q (T : Tiling ι) : Equiv.Perm T.Flags := T.s * T.r⁻¹

variable {F : T.Flags}

theorem s_inv_eq (F : T.Flags) : T.s⁻¹ F = T.s (T.s F) := rfl

theorem P_apply (F : T.Flags) : T.P F = T.s (T.t F) := by
  simp only [P, r, Equiv.Perm.mul_apply, s_inv_eq, s_three]

/-- Turning a triangle turns the translations. -/
theorem P_s_inv (F : T.Flags) : T.P (T.s⁻¹ F) = T.s⁻¹ (T.Q⁻¹ F) := by
  simp [P, Q]

theorem Clean.good (h : T.Clean F) {n : ℕ} (hn : n ≤ 12) {g : Equiv.Perm T.Flags}
    (hg : g ∈ T.words n) : T.Good (g F) := h g (words_mono hn hg)

theorem finite_not_clean (fin : {F | T.Final F}.Finite) : {F : T.Flags | ¬T.Clean F}.Finite := by
  refine ((T.finite_words 12).biUnion fun g _ =>
    (T.finite_not_good fin).preimage g.injective.injOn).subset fun F hF => ?_
  simp only [Set.mem_ofPred_eq, Clean, not_forall] at hF
  obtain ⟨g, hg, h⟩ := hF
  exact Set.mem_biUnion hg h

theorem Q_apply (h : T.Clean F) : T.Q F = T.t (T.r F) := by
  have h₁ := (h.good (by norm_num) (T.one_mem_words 0)).1.cycle.r_three
  simp only [Equiv.Perm.one_apply] at h₁
  have : T.r⁻¹ F = T.r (T.r F) := by rw [Equiv.Perm.inv_eq_iff_eq, h₁]
  rw [Q, Equiv.Perm.mul_apply, this, s_r]

theorem t_inv (h : ¬T.Six F.pt) : T.t⁻¹ F = T.t (T.t F) := by
  rw [Equiv.Perm.inv_eq_iff_eq, t_three h]

theorem PQ_comm_aux (h₁ : T.Cycle F) (h₂ : ¬T.Six (T.r F).pt) : T.P (T.Q F) = T.Q (T.P F) := by
  have e : T.r⁻¹ F = T.r (T.r F) := by rw [Equiv.Perm.inv_eq_iff_eq, h₁.r_three]
  have e' : T.Q F = T.t (T.r F) := by rw [Q, Equiv.Perm.mul_apply, e, s_r]
  rw [e', P_apply, ← t_inv h₂]
  simp [P, Q, r]

/-- The two translations commute. -/
theorem comm_dir {R : Equiv.Perm T.Flags} (hR : R = T.Q ∨ R = T.Q⁻¹) (F : T.Flags)
    (h : T.Clean F) : T.P (R F) = R (T.P F) := by
  rcases hR with rfl | rfl
  · exact PQ_comm_aux (h.good (by norm_num) (T.one_mem_words 0)).1.cycle
      (h.good (by norm_num) r_mem).2
  · have e : T.Q⁻¹ = T.r * T.s⁻¹ := by simp [Q]
    have m₁ : T.Q⁻¹ ∈ T.words 3 := e ▸ mul_mem_words r_mem s_inv_mem
    rw [Equiv.Perm.eq_inv_iff_eq, ← PQ_comm_aux (h.good (by norm_num) m₁).1.cycle
      (h.good (by norm_num) (mul_mem_words r_mem m₁)).2]
    simp

theorem t_s (h : T.Clean F) : T.t (T.s F) = T.P⁻¹ (T.Q F) := by
  have h₂ := (h.good (by norm_num) s_mem).2
  rw [Equiv.Perm.eq_inv_iff_eq, P_apply, ← t_inv h₂]
  simp [Q, r]

theorem t_s_inv (F : T.Flags) : T.t (T.s⁻¹ F) = T.s (T.Q⁻¹ F) := by
  have h : T.P (T.s⁻¹ F) = T.s⁻¹ (T.Q⁻¹ F) := P_s_inv F
  rw [P_apply] at h
  rw [← T.s.injective.eq_iff, h, s_inv_eq]

theorem t_eq (F : T.Flags) : T.t F = T.s⁻¹ (T.P F) := by simp [P_apply]

/-- **Going round a segment**: the signed sides of three neighbours have sum zero. -/
theorem a_sum (h : T.Clean F) : F.a + (T.P F).a + (T.Q F).a = 0 := by
  have h₁ := (h.good (by norm_num) (T.one_mem_words 0)).1.cycle
  simp only [Equiv.Perm.one_apply] at h₁
  have e₁ : (T.P F).a = (T.r F).a := by
    rw [← a_s (T.P F)]; simp [P]
  have e₂ : (T.Q F).a = (T.r (T.r F)).a := by
    have : T.r⁻¹ F = T.r (T.r F) := by rw [Equiv.Perm.inv_eq_iff_eq, h₁.r_three]
    rw [Q, Equiv.Perm.mul_apply, this, a_s]
  rw [e₁, e₂, h₁.sum]

/-- A set of clean flags that is closed under the translations contains a flag of each triangle, and
with its turns it is closed under `s` and `t`. -/
theorem closed_turns {S : Set T.Flags} (hS : ∀ F ∈ S, T.Clean F) (hP : ∀ F ∈ S, T.P F ∈ S)
    (hP' : ∀ F ∈ S, T.P⁻¹ F ∈ S) (hQ : ∀ F ∈ S, T.Q F ∈ S) (hQ' : ∀ F ∈ S, T.Q⁻¹ F ∈ S) :
    (∀ F ∈ S ∪ T.s '' S ∪ (⇑T.s⁻¹) '' S, T.s F ∈ S ∪ T.s '' S ∪ (⇑T.s⁻¹) '' S) ∧
      ∀ F ∈ S ∪ T.s '' S ∪ (⇑T.s⁻¹) '' S, T.t F ∈ S ∪ T.s '' S ∪ (⇑T.s⁻¹) '' S := by
  constructor
  · rintro _ ((hF | ⟨F, hF, rfl⟩) | ⟨F, hF, rfl⟩)
    · exact .inl (.inr ⟨_, hF, rfl⟩)
    · exact .inr ⟨F, hF, rfl⟩
    · exact .inl (.inl (by simpa using hF))
  · rintro _ ((hF | ⟨F, hF, rfl⟩) | ⟨F, hF, rfl⟩)
    · exact .inr ⟨_, hP _ hF, (t_eq _).symm⟩
    · rw [t_s (hS F hF)]
      exact .inl (.inl (hP' _ (hQ _ hF)))
    · rw [t_s_inv]
      exact .inl (.inr ⟨_, hQ' _ hF, rfl⟩)

theorem all_tiles {S : Set T.Flags} (ne : S.Nonempty) (hS : ∀ F ∈ S, T.Clean F)
    (hP : ∀ F ∈ S, T.P F ∈ S) (hP' : ∀ F ∈ S, T.P⁻¹ F ∈ S) (hQ : ∀ F ∈ S, T.Q F ∈ S)
    (hQ' : ∀ F ∈ S, T.Q⁻¹ F ∈ S) (i : ι) : ∃ F ∈ S, F.tile = i := by
  obtain ⟨cs, ct⟩ := closed_turns hS hP hP' hQ hQ'
  set U := S ∪ T.s '' S ∪ (⇑T.s⁻¹) '' S
  have tile_inv : ∀ F, (T.s⁻¹ F).tile = F.tile := fun F => by rw [s_inv_eq, tile_s, tile_s]
  have toS : ∀ F ∈ U, ∃ G ∈ S, G.tile = F.tile := by
    rintro _ ((hF | ⟨F, hF, rfl⟩) | ⟨F, hF, rfl⟩)
    · exact ⟨_, hF, rfl⟩
    · exact ⟨F, hF, (tile_s F).symm⟩
    · exact ⟨F, hF, (tile_inv F).symm⟩
  have cs' : ∀ F ∈ U, T.s⁻¹ F ∈ U := fun F hF => by rw [s_inv_eq]; exact cs _ (cs _ hF)
  have notSix : ∀ F ∈ U, ¬T.Six F.pt := by
    rintro _ ((hF | ⟨F, hF, rfl⟩) | ⟨F, hF, rfl⟩)
    · exact ((hS _ hF).good (by norm_num) (T.one_mem_words 0)).2
    · exact ((hS _ hF).good (by norm_num) s_mem).2
    · exact ((hS _ hF).good (by norm_num) s_inv_mem).2
  have ct' : ∀ F ∈ U, T.t⁻¹ F ∈ U := fun F hF => by
    rw [t_inv (notSix F hF)]; exact ct _ (ct _ hF)
  have cw : ∀ n, ∀ g ∈ T.words n, ∀ F ∈ U, g F ∈ U := by
    intro n
    induction n with
    | zero => rintro g rfl F hF; exact hF
    | succ n ih =>
      rintro _ ⟨a, ha, b, hb, rfl⟩ F hF
      have h := ih b hb F hF
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact h
      · exact cs _ h
      · exact cs' _ h
      · exact ct _ h
      · exact ct' _ h
  obtain ⟨F₀, hF₀⟩ := ne
  obtain ⟨G, rfl⟩ := T.exists_flags i
  refine all_on_line (A := {i | ∃ F ∈ S, F.tile = i}) F₀.pt (G.pt - F₀.pt) ?_ ⟨F₀, hF₀, rfl⟩
    (q₀ := 0) (by simpa using mem_pt F₀) (q₁ := 1) (by simpa using mem_pt G)
  rintro q _ ⟨F, hF, rfl⟩ j hi hj
  obtain ⟨g, hg, rfl⟩ := exists_word (hS F hF) hi hj
  exact toS _ (cw 8 g hg F (.inl (.inl hF)))

/-! ### The two cases -/

/-- A half-plane of the lattice in which all flags are regular and different: rows are orbits of
`P`, and `Q` or `Q⁻¹` leads from one row to the next. -/
structure HalfPlane (T : Tiling ι) where
  R : Equiv.Perm T.Flags
  dir : R = T.Q ∨ R = T.Q⁻¹
  z : T.Flags
  clean : ∀ (n : ℕ) (m : ℤ), T.Clean ((T.P ^ m) ((R ^ n) z))
  inj : ∀ (n n' : ℕ) (m m' : ℤ), (T.P ^ m) ((R ^ n) z) = (T.P ^ m') ((R ^ n') z) → n = n' ∧ m = m'

/-- Finitely many infinite orbits of `P` contain flags of almost all triangles, and on both ends of
each of them some power of `Q` is a power of `P`. -/
def Cylinder (T : Tiling ι) : Prop := ∃ Z : Set T.Flags, Z.Finite ∧
  {i | ∀ z ∈ Z, ∀ m : ℤ, ((T.P ^ m) z).tile ≠ i}.Finite ∧ ∀ z ∈ Z, Inf T.P z ∧
    (∃ N : ℕ, 0 < N ∧ ∃ l M : ℤ, ∀ m ≥ M, (T.Q ^ N) ((T.P ^ m) z) = (T.P ^ (m + l)) z) ∧
    ∃ N : ℕ, 0 < N ∧ ∃ l M : ℤ, ∀ m ≤ M, (T.Q ^ N) ((T.P ^ m) z) = (T.P ^ (m + l)) z

/-- An infinite orbit whose translates are all clean. -/
theorem halfPlane_or_cylinder_of_clean {R : Equiv.Perm T.Flags} (hR : R = T.Q ∨ R = T.Q⁻¹)
    {x : T.Flags} (hx : Inf T.P x) (h : ∀ (n : ℕ) (m : ℤ), T.Clean ((T.P ^ m) ((R ^ n) x))) :
    Nonempty (HalfPlane T) ∨ T.Cylinder := by
  have comm := comm_dir hR
  have row : ∀ k n : ℕ, ∀ m : ℤ, (R ^ k) ((T.P ^ m) ((R ^ n) x)) = (T.P ^ m) ((R ^ (n + k)) x) := by
    intro k n m
    rw [orbit_steps (C := T.Clean) comm (fun j _ m' => by
      rw [← Equiv.Perm.mul_apply (R ^ j), ← pow_add]; exact h _ _), ← Equiv.Perm.mul_apply (R ^ k),
      ← pow_add, add_comm]
  have row₀ : ∀ k : ℕ, ∀ m : ℤ, (R ^ k) ((T.P ^ m) x) = (T.P ^ m) ((R ^ k) x) := fun k m => by
    simpa using row k 0 m
  have inf : ∀ n, Inf T.P ((R ^ n) x) := fun n m hm => hx m (by
    rw [← row₀] at hm; exact (R ^ n).injective hm)
  by_cases inj : ∀ (n n' : ℕ) (m m' : ℤ),
      (T.P ^ m) ((R ^ n) x) = (T.P ^ m') ((R ^ n') x) → n = n' ∧ m = m'
  · exact .inl ⟨⟨R, hR, x, h, inj⟩⟩
  right
  -- some power of `R` is a power of `P`
  obtain ⟨N, hN, l, hl⟩ : ∃ N : ℕ, 0 < N ∧ ∃ l : ℤ, (R ^ N) x = (T.P ^ l) x := by
    push Not at inj
    obtain ⟨n, n', m, m', e, hne⟩ := inj
    wlog hlt : n < n' generalizing n n' m m'
    · rcases (not_lt.1 hlt).eq_or_lt with rfl | hlt
      · exact absurd ((inf n').injective e) (hne rfl)
      · exact this n' n m' m e.symm (fun h => by omega) hlt
    refine ⟨n' - n, by omega, m - m', ?_⟩
    rw [← row₀, ← row₀, show n' = n + (n' - n) by omega, pow_add, Equiv.Perm.mul_apply] at e
    have e := (R ^ n).injective e
    rw [row₀] at e
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, e, zpow_neg]
    simp
  have shift : ∀ n : ℕ, (R ^ (n + N)) x = (T.P ^ l) ((R ^ n) x) := fun n => by
    rw [pow_add, Equiv.Perm.mul_apply, hl, row₀]
  set S : Set T.Flags := {F | ∃ (n : ℕ) (m : ℤ), F = (T.P ^ m) ((R ^ n) x)}
  have cR : ∀ F ∈ S, R F ∈ S := by
    rintro _ ⟨n, m, rfl⟩
    exact ⟨n + 1, m, by simpa using row 1 n m⟩
  have cR' : ∀ F ∈ S, R⁻¹ F ∈ S := by
    rintro _ ⟨n, m, rfl⟩
    refine ⟨n + N - 1, m - l, ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq]
    have := row 1 (n + N - 1) (m - l)
    rw [pow_one, show n + N - 1 + 1 = n + N by omega, shift] at this
    rw [this, ← Equiv.Perm.mul_apply (T.P ^ (m - l)), ← zpow_add, sub_add_cancel]
  have cQ : (∀ F ∈ S, T.Q F ∈ S) ∧ ∀ F ∈ S, T.Q⁻¹ F ∈ S := by
    rcases hR with rfl | rfl
    · exact ⟨cR, cR'⟩
    · exact ⟨by simpa using cR', cR⟩
  have cov := all_tiles (S := S) ⟨x, 0, 0, by simp⟩ (by rintro _ ⟨n, m, rfl⟩; exact h n m)
    (by rintro _ ⟨n, m, rfl⟩; exact ⟨n, 1 + m, by rw [zpow_add, zpow_one]; rfl⟩)
    (by rintro _ ⟨n, m, rfl⟩; exact ⟨n, -1 + m, by rw [zpow_add, zpow_neg_one]; rfl⟩) cQ.1 cQ.2
  refine ⟨(fun n => (R ^ n) x) '' Set.Iio N, (Set.finite_Iio N).image _, ?_, ?_⟩
  · refine Set.Finite.subset Set.finite_empty fun i hi => ?_
    obtain ⟨_, ⟨n, m, rfl⟩, e⟩ := cov i
    have red : ∀ n : ℕ, ∃ k < N, ∃ m : ℤ, (R ^ n) x = (T.P ^ m) ((R ^ k) x) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n < N
        · exact ⟨n, hn, 0, by simp⟩
        · obtain ⟨k, hk, m, e⟩ := ih (n - N) (by omega)
          refine ⟨k, hk, l + m, ?_⟩
          rw [show n = n - N + N by omega, shift, e, zpow_add, Equiv.Perm.mul_apply]
    obtain ⟨k, hk, m', e'⟩ := red n
    refine hi _ ⟨k, hk, rfl⟩ (m + m') ?_
    rw [zpow_add, Equiv.Perm.mul_apply, ← e', e]
  · rintro _ ⟨n, -, rfl⟩
    have per : ∀ m : ℤ, (R ^ N) ((T.P ^ m) ((R ^ n) x)) = (T.P ^ (m + l)) ((R ^ n) x) := fun m => by
      rw [row, shift, zpow_add, Equiv.Perm.mul_apply]
    obtain ⟨l', hl'⟩ : ∃ l' : ℤ, ∀ m : ℤ,
        (T.Q ^ N) ((T.P ^ m) ((R ^ n) x)) = (T.P ^ (m + l')) ((R ^ n) x) := by
      rcases hR with rfl | rfl
      · exact ⟨l, per⟩
      · refine ⟨-l, fun m => ?_⟩
        have := per (m + -l)
        rw [neg_add_cancel_right, inv_pow, Equiv.Perm.inv_eq_iff_eq] at this
        exact this.symm
    exact ⟨inf n, ⟨N, hN, l', 0, fun m _ => hl' m⟩, N, hN, l', 0, fun m _ => hl' m⟩

/-- Only finitely many flags have finite orbits under both translations. -/
theorem finite_small (fin : {F : T.Flags | ¬T.Clean F}.Finite) :
    {F | ¬Inf T.P F ∧ ¬Inf T.Q F}.Finite := by
  have comm := comm_dir (T := T) (.inl rfl)
  have f₁ : (⋃ e ∈ {F : T.Flags | ¬T.Clean F ∧ ¬Inf T.P F},
      Set.range fun m : ℤ => (T.P ^ m) e).Finite :=
    (fin.subset fun F (hF : F ∈ {F | ¬T.Clean F ∧ ¬Inf T.P F}) => hF.1).biUnion
      fun e he => finite_orbit he.2
  refine ((f₁.subset (Set.inter_subset_left (t := {F | ¬Inf T.Q F}))).biUnion fun e he =>
    finite_orbit (P := T.Q) he.2).subset ?_
  rintro F ⟨hP, hQ⟩
  -- finiteness passes to the translates as long as they are clean
  have fin_orbit : ∀ n : ℕ, (∀ k < n, ∀ m : ℤ, T.Clean ((T.P ^ m) ((T.Q ^ k) F))) →
      ¬Inf T.P ((T.Q ^ n) F) := by
    intro n h hn
    obtain ⟨N, hN, e⟩ := exists_period hP
    have := hn N (by rw [← orbit_steps (C := T.Clean) comm h, zpow_natCast, e])
    omega
  by_cases all : ∀ (n : ℕ) (m : ℤ), T.Clean ((T.P ^ m) ((T.Q ^ n) F))
  · -- a finite part that is closed under everything
    exfalso
    obtain ⟨N, hN, hF⟩ := exists_period hQ
    have mod : ∀ n : ℕ, (T.Q ^ (n + N)) F = (T.Q ^ n) F := fun n => by
      rw [pow_add, Equiv.Perm.mul_apply, hF]
    have row : ∀ n : ℕ, ∀ m : ℤ, T.Q ((T.P ^ m) ((T.Q ^ n) F)) = (T.P ^ m) ((T.Q ^ (n + 1)) F) :=
      fun n m => by rw [orbit_step (C := T.Clean) comm (all n), pow_succ', Equiv.Perm.mul_apply]
    set S : Set T.Flags := {G | ∃ (n : ℕ) (m : ℤ), G = (T.P ^ m) ((T.Q ^ n) F)}
    have finS : S.Finite := by
      refine ((Set.finite_Iio N).biUnion fun n _ =>
        finite_orbit (fin_orbit n fun k _ => all k)).subset ?_
      rintro _ ⟨n, m, rfl⟩
      have red : ∀ n : ℕ, (T.Q ^ n) F = (T.Q ^ (n % N)) F := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          by_cases hn : n < N
          · rw [Nat.mod_eq_of_lt hn]
          · conv_lhs => rw [show n = n - N + N by omega, mod, ih (n - N) (by omega)]
            rw [← Nat.mod_eq_sub_mod (not_lt.1 hn)]
      exact Set.mem_biUnion (x := n % N) (Nat.mod_lt n hN) ⟨m, by rw [red n]⟩
    obtain ⟨cs, ct⟩ := closed_turns (S := S) (by rintro _ ⟨n, m, rfl⟩; exact all n m)
      (by rintro _ ⟨n, m, rfl⟩; exact ⟨n, 1 + m, by rw [zpow_add, zpow_one]; rfl⟩)
      (by rintro _ ⟨n, m, rfl⟩; exact ⟨n, -1 + m, by rw [zpow_add, zpow_neg_one]; rfl⟩)
      (by rintro _ ⟨n, m, rfl⟩; exact ⟨n + 1, m, row n m⟩)
      (by
        rintro _ ⟨n, m, rfl⟩
        refine ⟨n + N - 1, m, ?_⟩
        rw [Equiv.Perm.inv_eq_iff_eq, row, show n + N - 1 + 1 = n + N by omega, mod])
    exact not_finite_invariant ⟨F, Or.inl (Or.inl ⟨0, 0, by simp⟩)⟩ cs ct
      ((finS.union (finS.image _)).union (finS.image _))
  · classical
    push Not at all
    obtain ⟨m, hm⟩ := Nat.find_spec all
    have before : ∀ k < Nat.find all, ∀ m : ℤ, T.Clean ((T.P ^ m) ((T.Q ^ k) F)) := fun k hk m => by
      have := Nat.find_min all hk
      push Not at this
      exact this m
    set n := Nat.find all
    refine Set.mem_biUnion (x := (T.Q ^ n) F) ⟨Set.mem_biUnion (x := (T.P ^ m) ((T.Q ^ n) F))
      ⟨hm, fun h => fin_orbit n before ?_⟩ ⟨-m, by simp⟩, fun h => hQ ?_⟩ ⟨-(n : ℤ), by simp⟩
    · simpa using h.zpow (-m)
    · simpa using h.zpow (-(n : ℤ))

/-- **Cylinder or half-plane.** -/
theorem halfPlane_or_cylinder (fin : {F | T.Final F}.Finite) :
    Nonempty (HalfPlane T) ∨ T.Cylinder := by
  have finC := T.finite_not_clean fin
  have comm := comm_dir (T := T) (.inl rfl)
  by_cases hH : Nonempty (HalfPlane T)
  · exact .inl hH
  by_cases hC : T.Cylinder
  · exact .inr hC
  right
  let st : Setoid T.Flags := Equiv.Perm.SameCycle.setoid T.P
  have rel : ∀ {x y : T.Flags} {m m' : ℤ}, (T.P ^ m) x = (T.P ^ m') y →
      (Quotient.mk st x) = Quotient.mk st y := fun {x y m m'} e =>
    Quotient.sound ⟨-m' + m, by rw [zpow_add, Equiv.Perm.mul_apply, e]; simp⟩
  -- there are finitely many infinite orbits of `P`
  have finW : {q : Quotient st | Inf T.P q.out}.Finite := by
    by_contra hW
    have hW' : ({q : Quotient st | Inf T.P q.out} \
        {q | ∃ m : ℤ, ¬T.Clean ((T.P ^ m) q.out)}).Infinite := by
      refine Set.Infinite.sdiff hW ((finC.image (Quotient.mk st)).subset ?_)
      rintro q ⟨m, hm⟩
      refine ⟨_, hm, ?_⟩
      rw [rel (x := (T.P ^ m) q.out) (y := q.out) (m := 0) (m' := m) (by simp), Quotient.out_eq]
    set W := {q : Quotient st | Inf T.P q.out} \ {q | ∃ m : ℤ, ¬T.Clean ((T.P ^ m) q.out)}
    -- going up from such an orbit we meet the finite set of flags that are not clean
    have up : ∀ q ∈ W, ∃ (n : ℕ) (e : T.Flags), ¬T.Clean e ∧
        (∃ m : ℤ, (T.Q ^ n) q.out = (T.P ^ m) e) ∧
        ∀ k < n, ∀ m : ℤ, T.Clean ((T.P ^ m) ((T.Q ^ k) q.out)) := by
      classical
      intro q hq
      have ex : ∃ (n : ℕ) (m : ℤ), ¬T.Clean ((T.P ^ m) ((T.Q ^ n) q.out)) := by
        by_contra! h
        exact (halfPlane_or_cylinder_of_clean (.inl rfl) hq.1 h).elim hH hC
      obtain ⟨m, hm⟩ := Nat.find_spec ex
      refine ⟨Nat.find ex, _, hm, ⟨-m, by simp⟩, fun k hk m => ?_⟩
      have := Nat.find_min ex hk
      push Not at this
      exact this m
    have : Nonempty T.Flags := by
      obtain ⟨q, -⟩ := hW'.nonempty
      exact ⟨q.out⟩
    choose! n e he hm hn using up
    -- infinitely many of these orbits lead to the same flag `e₀`
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : T.Flags, {q ∈ W | e q = e₀}.Infinite := by
      by_contra! h
      refine hW' ((finC.biUnion fun e₀ _ => h e₀).subset fun q hq => ?_)
      exact Set.mem_biUnion (he q hq) ⟨hq, rfl⟩
    have inj : Set.InjOn n {q ∈ W | e q = e₀} := by
      rintro q ⟨hq, h₁⟩ q' ⟨hq', h₂⟩ hnn
      obtain ⟨m', hm'⟩ := hm q' hq'
      obtain ⟨m, hm⟩ := hm q hq
      rw [h₁] at hm
      rw [h₂] at hm'
      have a₁ := orbit_steps (C := T.Clean) comm (hn q hq) (-m)
      have a₂ := orbit_steps (C := T.Clean) comm (hn q' hq') (-m')
      rw [hm] at a₁
      rw [hm', ← hnn] at a₂
      have := rel ((T.Q ^ n q).injective (a₁.trans ((by simp : _ = e₀).trans
        ((by simp : _ = e₀).symm.trans a₂.symm))))
      rwa [Quotient.out_eq, Quotient.out_eq] at this
    -- so all rows below `e₀` are clean
    have below : ∀ k : ℕ, ∃ y : T.Flags, (T.Q⁻¹ ^ (k + 1)) e₀ = y ∧ Inf T.P y ∧
        ∀ m : ℤ, T.Clean ((T.P ^ m) y) := by
      intro k
      obtain ⟨-, ⟨q, ⟨hq, rfl⟩, rfl⟩, hk⟩ := (he₀.image inj).exists_gt k
      obtain ⟨m, hm⟩ := hm q hq
      set j := n q - (k + 1)
      have hj : n q = k + 1 + j := by omega
      have a : (T.Q ^ (k + 1)) ((T.P ^ (-m)) ((T.Q ^ j) q.out)) = e q := by
        rw [orbit_steps (C := T.Clean) comm fun i hi m' => ?_]
        · rw [← Equiv.Perm.mul_apply (T.Q ^ (k + 1)), ← pow_add, ← hj, hm]; simp
        · rw [← Equiv.Perm.mul_apply (T.Q ^ i), ← pow_add]
          exact hn q hq _ (by omega) m'
      refine ⟨_, by rw [inv_pow, Equiv.Perm.inv_eq_iff_eq, a], ?_, fun m' => ?_⟩
      · refine Inf.zpow (fun m' h' => hq.1 m' ?_) _
        rw [← orbit_steps (C := T.Clean) comm fun i hi => hn q hq i (by omega)] at h'
        exact (T.Q ^ j).injective h'
      · rw [← Equiv.Perm.mul_apply (T.P ^ m'), ← zpow_add]
        exact hn q hq j (by omega) _
    refine (halfPlane_or_cylinder_of_clean (R := T.Q⁻¹) (x := T.Q⁻¹ e₀) (.inr rfl) ?_ ?_).elim hH hC
    · obtain ⟨y, rfl, h, -⟩ := below 0
      simpa using h
    · intro k m
      obtain ⟨y, rfl, -, h⟩ := below k
      simpa [pow_succ] using h m
  have cover : ∀ x, Inf T.P x → ∃ z ∈ Quotient.out '' {q : Quotient st | Inf T.P q.out},
      ∃ m : ℤ, x = (T.P ^ m) z := by
    intro x hx
    obtain ⟨m, hm⟩ : T.P.SameCycle x (Quotient.mk st x).out :=
      Quotient.exact (Quotient.out_eq (Quotient.mk st x)).symm
    exact ⟨_, ⟨_, by rw [Set.mem_ofPred_eq, ← hm]; exact hx.zpow m, rfl⟩, -m, by rw [← hm]; simp⟩
  refine ⟨Quotient.out '' {q : Quotient st | Inf T.P q.out}, finW.image _, ?_, ?_⟩
  · refine ((finite_small finC).image Flags.tile).subset fun i hi => ?_
    obtain ⟨F, rfl⟩ := T.exists_flags i
    have no : ∀ G : T.Flags, G.tile = F.tile → ¬Inf T.P G := fun G hG h => by
      obtain ⟨z, hz, m, rfl⟩ := cover G h
      exact hi z hz m hG
    refine ⟨F, ⟨no F rfl, fun h => no (T.s⁻¹ F) (by rw [s_inv_eq, tile_s, tile_s]) ?_⟩, rfl⟩
    -- turning the triangle exchanges the orbits of `P` and `Q`
    have turn : ∀ m : ℤ, (T.P ^ m) (T.s⁻¹ F) = T.s⁻¹ ((T.Q⁻¹ ^ m) F) := by
      have : T.P = T.s⁻¹ * T.Q⁻¹ * T.s := by simp [P, Q, mul_assoc]
      intro m
      have e : T.P ^ m = T.s⁻¹ * T.Q⁻¹ ^ m * T.s := by
        rw [this]; simpa using conj_zpow (a := T.s⁻¹) (b := T.Q⁻¹) (i := m)
      rw [e, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply T.s, mul_inv_cancel,
        Equiv.Perm.one_apply]
    intro m hm
    rw [turn] at hm
    exact h.inv m (T.s⁻¹.injective hm)
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨hq, exists_end_period (C := T.Clean) comm finC (finW.image _) cover hq, ?_⟩
    have inf_inv : ∀ {x : T.Flags}, Inf T.P⁻¹ x → Inf T.P x := fun h => by simpa using h.inv
    obtain ⟨N, hN, l, M, h⟩ := exists_end_period (P := T.P⁻¹) (R := T.Q)
      (C := fun x => T.Clean (T.P⁻¹ x)) (fun x hx => by
        have := comm _ hx
        rw [Equiv.Perm.inv_eq_iff_eq, this]; simp)
      (finC.preimage T.P⁻¹.injective.injOn) (finW.image _) (fun x hx => by
        obtain ⟨z, hz, m, h⟩ := cover x (inf_inv hx)
        exact ⟨z, hz, -m, by simpa using h⟩) (x := q.out) hq.inv
    refine ⟨N, hN, -l, -M, fun m hm => ?_⟩
    have := h (-m) (by omega)
    simp only [inv_zpow', neg_neg] at this
    rw [this]; congr 2; ring

end Tiling
end Repeats
