import OMAReductions.R_Erdos494_erdos_494_variants_gordon_fraenkel_straus_R1_H2_R1

/-!
Proof of `OMA.R_Erdos494_erdos_494_variants_gordon_fraenkel_straus_R1_H2_R1.H2`.

Put `x = d b`. Since `a ≠ b`, `|d b - d a| = d |b - a| ≥ d`, so the condition gives
`d < x ^ (1 - ε) = x / x ^ ε`, i.e. `d x ^ ε < x = d b`, hence `x ^ ε < b`.
Raising to the power `1 / ε` gives `d ≤ x < b ^ (1 / ε)`, so only finitely many `d` qualify.
-/

theorem OMA.solution :
    OMA.R_Erdos494_erdos_494_variants_gordon_fraenkel_straus_R1_H2_R1.H2 := by
  intro ε a b hε ha hb hab
  apply (Set.finite_Iio (⌈(b : ℝ) ^ (1 / ε)⌉₊)).subset
  rintro d ⟨hd, hlt⟩
  have hba : (1 : ℤ) ≤ |(b : ℤ) - a| :=
    Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hab.symm))
  have hgap : (1 : ℝ) ≤ |(b : ℝ) - a| := by exact_mod_cast hba
  have dp : (0 : ℝ) < d := by positivity
  have xp : (0 : ℝ) < (d : ℝ) * b := by positivity
  push_cast at hlt
  rw [← mul_sub, abs_mul, abs_of_pos dp, Real.rpow_sub xp, Real.rpow_one] at hlt
  have h := (mul_le_mul_of_nonneg_left hgap dp.le).trans_lt hlt
  rw [mul_one, lt_div_iff₀ (Real.rpow_pos_of_pos xp ε), mul_lt_mul_iff_right₀ dp] at h
  apply Nat.lt_ceil.mpr
  rw [one_div]
  exact (le_mul_of_one_le_right dp.le (Nat.one_le_cast.mpr hb)).trans_lt
    ((Real.lt_rpow_inv_iff_of_pos xp.le (Nat.cast_nonneg b) hε).2 h)
