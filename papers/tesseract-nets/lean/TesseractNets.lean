import Blocks

namespace TesseractNets

/-- Unique projection values also exclude coincident cells in the placed list. -/
theorem Good.distinct {s : List Cell} {n : Nat} (h : Good s n) : s.Nodup := by
  have nd : (s.map phi).Nodup := h.proj.nodup_iff.mpr
    (List.nodup_range.map Int.ofNat (by intro x y he; exact fun h => he (Int.ofNat.inj h)))
  exact (List.pairwise_map.mp nd).imp (by intro a b f e; exact f (congrArg phi e))

/-- The placed cells form the requested finite fundamental domain. -/
def Result (ts : List Triple) (m : Nat) : Prop :=
  ∃ s, Placed (ts.map cells) s ∧ s.length = m ∧ s.Nodup ∧
    Good s m ∧ Tiles s m

/-- Any nonempty selection, in any order. Repetitions are permitted. -/
theorem interchangeable (ts : List Triple) (ne : ts ≠ []) (allowed : ts ⊆ blocks) :
    Result ts (24 * ts.length) := by
  have valid : ∀ s ∈ ts.map cells, Good s 24 := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    exact (blocks_checked t (allowed ht)).patch
  obtain ⟨s,placed,h⟩ := assemble _ (by decide : 0 < 24) (by simpa using ne : ts.map cells ≠ []) valid
  rw [List.length_map] at h
  exact ⟨s,placed,h.size,h.distinct,h,h.tiles (Nat.mul_pos (by decide) (List.length_pos_iff.mpr ne))⟩

/-- Zero-based indices, block i consists of file lines 3i+1 to 3i+3. -/
def block (i : Fin 87) := blocks[i.val]'(by rw [blocks_length]; exact i.isLt)

theorem indexed (is : List (Fin 87)) (ne : is ≠ []) :
    Result (is.map block) (24 * is.length) := by
  rw [← List.length_map (f := block) (as := is)]
  apply interchangeable _ (by simpa using ne)
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact List.getElem_mem _

theorem allBlocks : Result blocks 2088 := by
  have h := interchangeable blocks (by intro e; have := blocks_length; rw [e] at this; contradiction)
    (fun _ x => x)
  rw [blocks_length] at h
  exact h

end TesseractNets
