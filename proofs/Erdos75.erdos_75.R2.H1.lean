import OMAReductions.R_Erdos75_erdos_75_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R2.H1 := by
  rintro ⟨V, G, hχ, hV, h⟩
  refine ⟨V, G, hχ, hV, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  rw [div_lt_iff₀ hε] at hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; linarith)
  filter_upwards [h m hm0, Filter.eventually_ge_atTop 1] with n hn hn1 H hH
  obtain ⟨I, hIs, hIi, hlt⟩ := hn H hH
  refine ⟨I, hIs, hIi, ?_⟩
  show (n : ℝ) ^ (1 - ε) < I.card
  apply lt_of_pow_lt_pow_left₀ m (by positivity)
  refine lt_of_le_of_lt (b := (n : ℝ) ^ (m - 1)) ?_ (by exact_mod_cast hlt)
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast,
    Nat.cast_sub hm0, Nat.cast_one]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
  linarith
