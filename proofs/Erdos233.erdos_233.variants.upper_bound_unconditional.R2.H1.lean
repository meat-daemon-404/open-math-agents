import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2

-- Step Erdos233.erdos_233.variants.upper_bound_unconditional.R2.H1: Nat.log 2 N <= 2 log N, so the integer bound with (Nat.log 2 N)^4 gives O(N (log N)^4) with constant 16 C.
-- Credit: @58trgrgy2s-oss

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1 := by
  rintro ⟨C, N₀, hC⟩
  refine IsBigO.of_bound (16 * C) ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hl := Real.log_natCast_nonneg N
  have hb : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
    refine le_trans (b := Real.logb 2 N) (by exact_mod_cast Real.natLog_le_logb N 2) ?_
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith [Real.log_two_gt_d9]
  have hs : (∑ n ∈ Finset.range N, ((primeGap n : ℕ) : ℝ) ^ 2) ≤
      C * N * ((Nat.log 2 N : ℕ) : ℝ) ^ 4 := by exact_mod_cast hC N hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc _ ≤ C * N * ((Nat.log 2 N : ℕ) : ℝ) ^ 4 := hs
    _ ≤ C * N * (2 * Real.log N) ^ 4 := by gcongr
    _ = 16 * C * (N * (Real.log N) ^ 4) := by ring
