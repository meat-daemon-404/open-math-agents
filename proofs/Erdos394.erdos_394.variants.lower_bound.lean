import FormalConjectures.ErdosProblems.«394»
import Mathlib.NumberTheory.Chebyshev

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos394.erdos_394.variants.lower_bound.lean
-- Shorter interval estimate by @meat-daemon-404, using the square-root error for psi - theta.
open Finset Filter Asymptotics Nat Chebyshev

theorem OMA.solution : type_of% @Erdos394.erdos_394.variants.lower_bound := by
  have T {p : ℕ} (hp : p.Prime) : Erdos394.t 2 p = p - 1 := by
    have := hp.one_lt
    refine Erdos394.t_eq_of (by omega) ?_ fun m hm hm0 => ?_ <;>
      simp only [prod_range_succ, prod_range_zero, one_mul, add_zero]
    · rw [Nat.sub_add_cancel this.le]; exact dvd_mul_left _ _
    · have := mem_range.1 hm
      exact hp.not_dvd_mul (not_dvd_of_pos_of_lt hm0 (by omega)) (not_dvd_of_pos_of_lt (by omega) (by omega))
  refine IsBigO.of_bound 128 ?_
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  filter_upwards [eventually_ge_atTop (64 : ℕ),
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (8*C)] with n hn hs
  simp only [Function.comp_apply] at hs
  rify at hn
  have L : 0 < Real.log n := Real.log_pos (by linarith)
  have G : n / 4 ≤ theta n - theta (n / 16) := by
    have err := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg n)
    have small := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/8 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), show Real.log 8 = 3 * Real.log 2 by
      rw [← Real.log_rpow two_pos]; norm_num] at small
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [← Real.log_rpow two_pos]; norm_num
    have up := theta_le_log4_mul_x (x := n / 16) (by positivity)
    rw [h4] at up
    nlinarith [psi_ge n, hC n, Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      Real.log_two_gt_d9, Real.log_two_lt_d9]
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE, Nat.floor_div_ofNat, Nat.floor_natCast,
    ← sum_sdiff fun p hp => mem_primesLE.2 ⟨(mem_primesLE.1 hp).1.trans (n.div_le_self 16), (mem_primesLE.1 hp).2⟩,
    add_sub_cancel_right] at G
  replace G := mul_le_mul_of_nonneg_left G (show 0 ≤ n / (32 * Real.log n) by positivity)
  rw [mul_sum] at G
  replace G := G.trans <| (sum_le_sum (g := fun p => (Erdos394.t 2 p : ℝ)) fun p hp => ?_).trans <|
    sum_le_sum_of_subset_of_nonneg (t := Icc 1 n)
      (fun p hp => by rw [Finset.mem_sdiff, mem_primesLE] at hp; exact mem_Icc.2 ⟨hp.1.2.pos, hp.1.1⟩)
      fun _ _ _ => Nat.cast_nonneg _
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show (n : ℝ) ^ 2 / Real.log n = 128 * (n / (32 * Real.log n) * (n / 4)) by ring]
    change _ ≤ 128 * ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ)
    linarith
  · rw [Finset.mem_sdiff, mem_primesLE, mem_primesLE] at hp
    obtain ⟨⟨h, q⟩, g⟩ := hp
    have : n ≤ p * 16 := by
      by_contra! h; exact g ⟨by omega, q⟩
    rw [T q, Nat.cast_pred q.pos]
    rify at this h
    have := q.one_lt
    have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) (show 0 ≤ n / (32 * Real.log n) by positivity)
    have : n / (32 * Real.log n) * Real.log n = n / 32 := by field_simp
    linarith
