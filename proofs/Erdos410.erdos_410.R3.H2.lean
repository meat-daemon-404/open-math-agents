import OMAReductions.R_Erdos410_erdos_410_R3

-- Every positive multiple a of N! has sigma a at least a times the harmonic number H_N,
-- since a/k is a divisor of a for each k up to N; and H_N is at least log (N + 1).

-- The divisor symmetry argument follows ANaka's board note 1337903.
open ArithmeticFunction Finset in
theorem OMA.solution : OMA.R_Erdos410_erdos_410_R3.H2 := by
  intro M
  let N := ⌊Real.exp (M : ℝ)⌋₊
  refine ⟨N.factorial, Nat.factorial_pos _, ?_⟩
  intro a ha hm
  have hl : (M : ℝ) ≤ (harmonic N : ℝ) := by
    simpa [N] using log_le_harmonic_floor (Real.exp M) (by positivity)
  have hd : Icc 1 N ⊆ a.divisors := by
    intro k hk
    obtain ⟨hk1, hkN⟩ := mem_Icc.mp hk
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_factorial hk1 hkN).trans hm, ha.ne'⟩
  rw [sigma_one_apply, ← Nat.sum_div_divisors a (fun d => d)]
  refine le_trans ?_ (sum_le_sum_of_subset (f := fun d => a / d) hd)
  have he : (↑(∑ d ∈ Icc 1 N, a / d : ℕ) : ℝ) = (harmonic N : ℝ) * a := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, sum_mul, Nat.cast_sum]
    refine sum_congr rfl fun d hd' => ?_
    have hp := (mem_Icc.mp hd').1
    rw [Nat.cast_div (Nat.mem_divisors.mp (hd hd')).1 (by positivity)]
    push_cast
    ring
  exact_mod_cast (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) a)).trans_eq he.symm
