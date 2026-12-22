import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1
-- Step Erdos295.erdos_295.R1.H2.R1.H1: hypothesis H1 of reduction Erdos295.erdos_295.R1.H2.R1
-- Credit: @lennyRug

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1_H2_R1.H1 := by
  intro r
  dsimp only
  intro hr d hd hdv hdvd hu
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  obtain ⟨q, hq⟩ := hu
  have hcd : Nat.Coprime r.num.natAbs d :=
    Nat.Coprime.coprime_dvd_right hdvd (hcop.pow_right 2)
  have hdq : d ∣ q * r.den := by
    apply hcd.symm.dvd_of_dvd_mul_left
    rw [← mul_assoc, ← hq, add_mul, ← pow_two]
    exact dvd_add hdvd (dvd_mul_right d _)
  obtain ⟨z, hz⟩ := hdq
  have hq0 : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega, Nat.mul_zero] at hq
    omega
  have hqz : q < z := by
    suffices d * q < d * z from Nat.lt_of_mul_lt_mul_left this
    rw [← hz, mul_comm d]
    exact Nat.mul_lt_mul_of_pos_left hdv hq0
  refine ⟨q, z, hq0, hqz, hq.symm, ?_⟩
  have key : r = ((r.num.natAbs : ℕ) : ℚ) / (r.den : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le, Rat.num_div_den]
  have hv0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hq0' : (q : ℚ) ≠ 0 := by positivity
  have hz0' : (z : ℚ) ≠ 0 := by exact_mod_cast (hq0.trans hqz).ne'
  have hq' : (r.den : ℚ) + d = (r.num.natAbs : ℚ) * q := by exact_mod_cast hq
  qify at hz
  refine key.trans ?_
  rw [div_add_div _ _ hq0' hz0', div_eq_div_iff hv0 (mul_ne_zero hq0' hz0')]
  linear_combination (-(z : ℚ)) * hq' - hz
