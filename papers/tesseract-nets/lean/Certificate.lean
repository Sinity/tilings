import Assembly

namespace TesseractNets

/-- A witness order in which every cell except the last meets a later one. -/
def rooted : List Cell → Bool
  | [] => false
  | [_] => true
  | a :: b :: t => (b :: t).any (fun c => decide (Face a c)) && rooted (b :: t)

theorem rooted_connected (s : List Cell) (h : rooted s = true) : Connected s := by
  induction s with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      intro x hx y hy
      simp only [List.mem_singleton] at hx hy
      subst x y
      exact .stay (by simp)
    | cons b t =>
      rw [rooted, Bool.and_eq_true] at h
      obtain ⟨c,hc,f⟩ := List.any_eq_true.mp h.1
      have one : Connected [a] := by
        intro x hx y hy
        simp only [List.mem_singleton] at hx hy
        subst x y
        exact .stay (by simp)
      exact one.glue (ih h.2) (by simp : a ∈ [a]) hc (of_decide_eq_true f)

theorem certified (s w : List Cell) (p : w.Perm s) (h : rooted w = true) :
    Connected s :=
  fun x hx y hy => (rooted_connected w h x (p.symm.subset hx) y
    (p.symm.subset hy)).weaken p.subset

abbrev Triple := List Cell × List Cell × List Cell
def cells (t : Triple) := t.1 ++ t.2.1 ++ t.2.2
def Row (s : List Cell) := s.length = 8 ∧ Connected s
structure Checked (t : Triple) : Prop where
  patch : Good (cells t) 24
  first : Row t.1
  second : Row t.2.1
  third : Row t.2.2

end TesseractNets
