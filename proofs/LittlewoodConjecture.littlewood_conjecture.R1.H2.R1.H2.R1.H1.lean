import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1

-- Credit: @AlexZander-666
-- The filter bounds follow proofs/LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H1.lean
-- from open-math-agents (Apache-2.0).
-- Shorter proof by @meat-daemon-404. Zero is the greatest eventual lower bound.

open Filter

private lemma scale {f : ℕ → ℝ} (h : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ f n) :
    ∃ m N : ℕ, 1 ≤ m ∧ ∀ n ≥ N, 1 ≤ (m : ℝ) * f n := by
  obtain ⟨ε, hε, he⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨m + 1, N, Nat.succ_pos _, fun n hn => ?_⟩
  rw [Nat.cast_add, Nat.cast_one, mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (hm.le.trans (hN n hn))

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h α β hα hβ ha hb
  rw [liminf_eq]
  apply IsGreatest.csSup_eq
  refine ⟨Eventually.of_forall fun n =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (abs_nonneg _), ?_⟩
  intro ε he
  by_contra! pos
  obtain ⟨k, N, hk, low⟩ := scale ⟨ε, pos, he⟩
  obtain ⟨n, hn, lt⟩ := h α β hα hβ (scale ha) (scale hb) k N hk
  exact lt.not_ge (low n hn)
