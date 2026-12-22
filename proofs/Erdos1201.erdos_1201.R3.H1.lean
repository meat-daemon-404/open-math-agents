import OMAReductions.R_Erdos1201_erdos_1201_R3
import Mathlib

open Nat Filter Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1201_erdos_1201_R3.H1 := by
  intro hcore ε hε η hη
  obtain ⟨t, ht0, htη⟩ := EReal.lt_iff_exists_real_btwn.mp hη
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (EReal.coe_pos.mp ht0)
  obtain ⟨k, N, hb⟩ := hcore ε hε (m + 1) (Nat.succ_pos m)
  refine ⟨k, le_trans (b := (((1 - 1 / ((m : ℝ) + 1)) : ℝ) : EReal)) ?_ ?_⟩
  · rw [EReal.coe_sub, EReal.coe_one]
    exact EReal.sub_le_sub le_rfl ((EReal.coe_lt_coe_iff.mpr hm).trans htη).le
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with x hx hx0
  apply EReal.coe_le_coe_iff.mpr
  have h := hb x hx
  rw [Nat.add_sub_cancel] at h
  have h' : (m : ℝ) * x ≤ ((m : ℝ) + 1) *
      (count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) := by exact_mod_cast h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), sub_mul, one_mul, div_mul_eq_mul_div,
    one_mul, sub_le_comm, le_div_iff₀ (by positivity)]
  linarith only [h']
