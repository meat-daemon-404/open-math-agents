import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1
import Mathlib

/-! From `f(n)^m ≤ C n^(3m+1)` for every `m ≥ 3` to `f(n) = O(n^(3+ε))`: take `m ≥ 1/ε`;
then `f(n)^m ≤ (C n^(3+ε))^m`. -/

namespace Erdos1087Bridge

lemma key (x y C ε : ℝ) (m : ℕ) (hm : 1 ≤ m) (hmε : 1 ≤ (m : ℝ) * ε) (hx : 0 ≤ x)
    (hy : 1 ≤ y) (hC : 1 ≤ C) (h : x ^ m ≤ C * y ^ (3 * m + 1)) :
    x ≤ C * y ^ (3 + ε) := by
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  apply (pow_le_pow_iff_left₀ hx (by positivity) (by omega : m ≠ 0)).mp
  rw [mul_pow]
  refine h.trans (mul_le_mul (le_self_pow₀ hC (by omega : m ≠ 0)) ?_
    (by positivity) (by positivity))
  rw [← Real.rpow_mul_natCast hy0, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hy
  push_cast
  linarith

end Erdos1087Bridge

open Erdos1087 in
theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H1 := by
  intro h ε hε _
  obtain ⟨m, hm⟩ := exists_nat_gt (max 3 (1 / ε))
  rw [max_lt_iff, div_lt_iff₀ hε] at hm
  have hm3 : 3 ≤ m := by exact_mod_cast hm.1.le
  obtain ⟨C, N, hC, hN⟩ := h m hm3
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1] with n hn hn1
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact Erdos1087Bridge.key _ _ _ ε m (by omega) hm.2.le (by positivity)
    (by exact_mod_cast hn1) (by exact_mod_cast hC) (by exact_mod_cast hN n hn)
