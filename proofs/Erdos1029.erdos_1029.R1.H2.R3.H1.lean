import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R3

-- Credit: @PieLord757 (first proof, #58321), @jured100 (#99757) and @faddat (receipt 102279).
-- Source: https://lefttosolve.com/r/102279

open Finset

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R3.H1 := by
  classical
  intro N E Φ c h0 step
  -- Choose a state below the threshold with the fewest uncoloured entries.
  have valid : ∃ n : ℕ, ∃ R B : Finset (Fin N × Fin N), R ⊆ E ∧ B ⊆ E ∧
      Disjoint R B ∧ Φ R B < c ∧ (E \ (R ∪ B)).card = n :=
    ⟨_, ∅, ∅, by simp, by simp, by simp, h0, rfl⟩
  obtain ⟨R, B, hR, hB, hd, hc, hn⟩ := Nat.find_spec valid
  refine ⟨R, hR, ?_⟩
  by_cases full : R ∪ B = E
  · rwa [← full, union_sdiff_cancel_left hd]
  obtain ⟨e, he, hm⟩ := step R B hR hB hd full
  have bad := Nat.find_min valid (lt_of_lt_of_eq (card_erase_lt_of_mem he) hn)
  simp only [mem_sdiff, mem_union, not_or] at he
  obtain ⟨heE, heR, heB⟩ := he
  exfalso
  apply bad
  rcases min_lt_iff.mp (hm.trans_lt hc) with h | h
  · exact ⟨_, _, insert_subset heE hR, hB, disjoint_insert_left.mpr ⟨heB, hd⟩,
      h, by rw [insert_union, sdiff_insert]⟩
  · exact ⟨_, _, hR, insert_subset heE hB, disjoint_insert_right.mpr ⟨heR, hd⟩,
      h, by rw [union_insert, sdiff_insert]⟩
