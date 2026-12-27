import OMAReductions.R_Erdos15_erdos_15_R2
import Mathlib

-- Step Erdos15.erdos_15.R2.H1: hypothesis H1 of reduction Erdos15.erdos_15.R2
-- Credit: @muhuuh
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/129386
-- The rational Cauchy bounds j·|s_m - s_n| ≤ 1 make the real partial sums (casts of s) a Cauchy
-- sequence (take 1/(j+1) < ε); ℝ is complete, so they converge.

open Filter Topology

theorem OMA.solution : OMA.R_Erdos15_erdos_15_R2.H1 := by
  intro h
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h (j + 1) (by omega)
  refine ⟨N, fun n hn => ?_⟩
  have hq := (Rat.cast_le (K := ℝ)).mpr (hN n hn N le_rfl)
  push_cast at hq
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hj
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < j + 1), mul_comm _ ((j : ℝ) + 1)]
  exact hq
