import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H1.lean
-- Shorter proof by @meat-daemon-404. Zero is the greatest eventual lower bound.

open Filter

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1.H1 := by
  intro α β h
  rw [liminf_eq]
  apply IsGreatest.csSup_eq
  refine ⟨Eventually.of_forall fun n =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (abs_nonneg _), ?_⟩
  intro ε le
  by_contra! pos
  obtain ⟨n, hn, low⟩ := ((h ε pos).and_eventually le).exists
  exact hn.not_ge (low.trans (mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) ((abs_sub_round _).trans (by norm_num))))
