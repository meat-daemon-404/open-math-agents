import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1

-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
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

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 := by
  intro h α p hp ha
  rw [liminf_eq]
  apply IsGreatest.csSup_eq
  refine ⟨Eventually.of_forall fun n =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Rat.cast_nonneg.mpr (padicNorm.nonneg _))) (abs_nonneg _), ?_⟩
  intro ε he
  by_contra! pos
  obtain ⟨k, N, hk, low⟩ := scale ⟨ε, pos, he⟩
  obtain ⟨n, hn, lt⟩ := h α p hp (scale ha) k (N+1) hk
  have : Fact p.Prime := ⟨hp⟩
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have eq : (padicNorm p (n : ℚ) : ℝ) = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
    rw [padicNorm.eq_zpow_of_nonzero hnq, padicValRat.of_nat, zpow_neg, zpow_natCast]
    push_cast
    rfl
  have posp : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have bound := low n (by omega)
  rw [eq] at bound
  apply lt.not_ge
  apply (one_le_div (by positivity : 0 < (p : ℝ) ^ padicValNat p n)).mp
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using bound
