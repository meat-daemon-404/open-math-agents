import OMAReductions.R_Erdos319_erdos_319_variants_lb_R1
import Mathlib

/-! Harmonic deficit: each omitted denominator in [B, N] contributes at least 1/N, and the sum of 1/i over [B, N] is at most log(N/(B-1)) by comparing 1/i with log i - log (i-1). -/

open Finset

namespace OMA.P2bErdos319H2
theorem term_le (i : ℕ) (hi : 2 ≤ i) :
    (1 : ℝ) / i ≤ Real.log i - Real.log ((i - 1 : ℕ) : ℝ) := by
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h := Real.log_le_sub_one_of_pos (show 0 < ((i : ℝ) - 1) / i by apply div_pos <;> linarith)
  rw [Real.log_div (by linarith) (by linarith)] at h
  have e : ((i : ℝ) - 1) / i - 1 = -(1 / i) := by field_simp; ring
  linarith

theorem harmonic (B N : ℕ) (hB : 2 ≤ B) (hBN : B - 1 ≤ N) :
    ∑ i ∈ Icc B N, (1 : ℝ) / i ≤ Real.log N - Real.log ((B : ℝ) - 1) := by
  induction N, hBN using Nat.le_induction with
  | base =>
    simp [Icc_eq_empty_of_lt (show B - 1 < B by omega), Nat.cast_sub (by omega : 1 ≤ B)]
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega : B ≤ n + 1)]
    have ht := term_le (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at ht
    linarith

end OMA.P2bErdos319H2

open OMA.P2bErdos319H2 in
theorem OMA.solution : OMA.R_Erdos319_erdos_319_variants_lb_R1.H2 := by
  intro B N S hB hBN hS hsum
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB1 : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hsumR : ∑ i ∈ S, (1 : ℝ) / i = 1 := by simpa using congrArg (fun q : ℚ => (q : ℝ)) hsum
  have hsplit := sum_sdiff hS (f := fun i : ℕ => (1 : ℝ) / i)
  have hH := harmonic B N hB (by omega)
  have hlow : ((Icc B N \ S).card : ℝ) / N ≤ ∑ i ∈ Icc B N \ S, (1 : ℝ) / i := by
    rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => one_div_le_one_div_of_le ?_ ?_
    · exact_mod_cast (show 0 < i by have := mem_Icc.mp (mem_sdiff.mp hi).1; omega)
    · exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hi).1).2
  rw [Real.log_div hN.ne' hB1.ne']
  rw [card_sdiff_of_subset hS, Nat.cast_sub (card_le_card hS)] at hlow
  linarith
