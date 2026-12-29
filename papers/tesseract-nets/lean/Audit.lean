import TesseractNets
open TesseractNets

#check assemble
#check interchangeable
#check indexed
#check allBlocks
#print Result
#print Tiles
#print Checked
#print Good
#print Placed
#print basis
#print axioms certified
#print axioms checked0
#print axioms checked86
#print axioms Good.attach
#print axioms Good.distinct
#print axioms assemble
#print axioms Good.tiles
#print axioms blocks_length
#print axioms blocks_checked
#print axioms interchangeable
#print axioms indexed
#print axioms allBlocks

-- First and last, reverse order, repeated index and full range.
example : Result ([0].map block) 24 := indexed [0] (by simp)
example : Result ([86].map block) 24 := indexed [86] (by simp)
example : Result ([86, 0, 0].map block) 72 := indexed [86, 0, 0] (by simp)
example : Result blocks 2088 := allBlocks

-- Empty placement cannot tile with zero volume.
example : ¬ Result [] 0 := by
  rintro ⟨s,_,sz,_,_,ht⟩
  obtain ⟨p,hp,_⟩ := ht (0,0,0)
  rw [List.eq_nil_of_length_eq_zero sz] at hp
  contradiction
