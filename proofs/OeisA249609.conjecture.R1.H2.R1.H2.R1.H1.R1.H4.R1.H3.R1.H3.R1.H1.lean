import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1

-- Step OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1
-- Credit: @meat-daemon-404
-- H1 := ∀ q : ℕ, q ≤ 300 → q % 1890 ∈ ([626, 1046, 1466, 1886] : List ℕ) →     ∃ k ∈ List.range' 1 (2^(3240*q+2801)),       OeisA249609.isEvil ((2^(3240*q+2801)).choose k) = true

-- The first possible residue is 626, outside the interval of this split.
-- The unrestricted residue problem is left to the other hypothesis.
theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro q hq h
  have bound := (Nat.mod_le q 1890).trans hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega
