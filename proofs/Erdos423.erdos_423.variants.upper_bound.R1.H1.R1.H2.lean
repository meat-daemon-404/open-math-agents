import OMAReductions.R_Erdos423_erdos_423_variants_upper_bound_R1_H1_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos423_erdos_423_variants_upper_bound_R1_H1_R1.H2 := by
  intro b d hbd r ⟨C, hC, hev⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine ⟨(3 : ℝ) ^ |r| * C, by positivity, eventually_atTop.2 ⟨2 * K + 2, fun m hm => ?_⟩⟩
  have hkpos : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < m / 2 by omega)
  have hpow : (m : ℝ) ^ r ≤ (3 : ℝ) ^ |r| * ((m / 2 : ℕ) : ℝ) ^ r := by
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr, ← Real.mul_rpow (by norm_num) hkpos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast (show m ≤ 3 * (m / 2) by omega)) hr
    · have hkm : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_le_self m 2
      refine (Real.rpow_le_rpow_of_nonpos hkpos hkm hr.le).trans ?_
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (abs_nonneg r))
  rw [mul_assoc]
  exact hpow.trans (mul_le_mul_of_nonneg_left
    ((hK (m / 2) (by omega)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hbd m) hC.le))
    (by positivity))
