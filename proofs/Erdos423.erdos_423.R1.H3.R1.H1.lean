import OMAReductions.R_Erdos423_erdos_423_R1_H3_R1

open Filter

-- A bound with multiplier m + 1 gives relative excess at most 1/(m + 1).
theorem OMA.solution : OMA.R_Erdos423_erdos_423_R1_H3_R1.H1 := by
  intro bound a ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK⟩ := bound a ha (m + 1) (Nat.succ_pos m)
  filter_upwards [eventually_ge_atTop K] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hm
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  have h := hK k hk
  rw [Nat.succ_mul (m + 1), Nat.add_comm ((m+1) * 2^k)] at h
  have excess : (m+1) * (a (2^k) - 2^k) ≤ 2^k := by
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
    exact h
  exact_mod_cast excess
