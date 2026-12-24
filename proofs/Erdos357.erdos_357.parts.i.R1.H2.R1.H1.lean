import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1.H1 := by
  intro h j hj ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC⟩ := h j hj (m + 1) (by omega)
  refine ⟨C, fun c hc k a ha hd => ?_⟩
  have hb := (Nat.cast_le (α := ℝ)).mpr (hC c hc k a ha hd)
  push_cast at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg c))
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  exact hb
