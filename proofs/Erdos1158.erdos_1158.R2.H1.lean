import OMAReductions.R_Erdos1158_erdos_1158_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R2.H1 := by
  intro hcore t r ht hr ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  set R : ℕ := r ^ (t - 1) with hR
  have hRpos : 0 < R := by positivity
  have hRR : (0 : ℝ) < R := by exact_mod_cast hRpos
  have hkε : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by simpa using hm.le
  have hrpow : (r : ℝ) ^ (1 - (t : ℝ)) = 1 / (R : ℝ) := by
    have e1 : (1 - (t : ℝ)) = -(((t - 1 : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, hR]
    push_cast; ring
  filter_upwards [hcore t r ht hr (m + 1) (Nat.succ_pos m), eventually_ge_atTop 1] with n hb hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  set a : ℝ := (t : ℝ) - 1 / (R : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) with ha
  have e : ((n : ℝ) ^ a) ^ ((m + 1) * R) * (n : ℝ) ^ ((m + 1) + R) =
      (n : ℝ) ^ (t * (m + 1) * R) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ a), ← Real.rpow_mul hnp.le,
      ← Real.rpow_natCast (n : ℝ) ((m + 1) + R), ← Real.rpow_add hnp,
      ← Real.rpow_natCast (n : ℝ) (t * (m + 1) * R)]
    congr 1
    rw [ha]; push_cast; field_simp; ring
  have hb' : (n : ℝ) ^ (t * (m + 1) * R) ≤
      (Hypergraph.partiteExtremalNumber n t r : ℝ) ^ ((m + 1) * R) * (n : ℝ) ^ ((m + 1) + R) := by
    exact_mod_cast hb
  refine le_trans (b := (n : ℝ) ^ a) (Real.rpow_le_rpow_of_exponent_le hn1 ?_) ?_
  · rw [ha, hrpow]
    exact sub_le_sub_left hkε _
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) a)
    (Nat.cast_nonneg _) (by positivity : (m + 1) * R ≠ 0)).mp
  exact le_of_mul_le_mul_right (e.le.trans hb') (by positivity)
