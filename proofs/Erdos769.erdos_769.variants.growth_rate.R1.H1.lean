import OMAReductions.R_Erdos769_erdos_769_variants_growth_rate_R1

/-!
Applies metric completeness of `ℝ` (`cauchySeq_tendsto_of_complete`) to deduce existence of
the limit `γ = lim_{n → ∞} log c(n) / (n * log n)` from the explicit Cauchy bound.
-/

theorem OMA.solution : OMA.R_Erdos769_erdos_769_variants_growth_rate_R1.H1 := by
  rintro ⟨c, hcut, hcauchy⟩
  refine ⟨c, hcut, cauchySeq_tendsto_of_complete ?_⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hcauchy (k + 1) (Nat.succ_pos k)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hk
  rw [le_div_iff₀ (by positivity)]
  simpa only [Nat.cast_add, Nat.cast_one] using hN m hm n hn
