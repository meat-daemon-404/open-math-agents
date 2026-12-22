import OMAReductions.R_Erdos325_erdos_325_R2

-- Step Erdos325.erdos_325.R2.H1: hypothesis H1 of reduction Erdos325.erdos_325.R2
-- Credit: @survexman

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R2.H1 := by
  intro h k hk
  obtain ⟨C, N, hCN⟩ := h k hk
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  filter_upwards [Filter.eventually_ge_atTop N] with x hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_natCast]
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg x) (3 / (k : ℝ)))
    (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg _)) hk0).mp
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), div_mul_cancel₀ _ hkpos.ne', mul_pow]
  norm_num
  exact_mod_cast hCN x hx
