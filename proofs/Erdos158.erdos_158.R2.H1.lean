import OMAReductions.R_Erdos158_erdos_158_R2
import Mathlib

open Filter Set

theorem OMA.solution : OMA.R_Erdos158_erdos_158_R2.H1 := by
  intro hcore A hI hB
  set u : ℕ → ℝ := fun N => ((A ∩ Iio N).ncard : ℝ) * (N : ℝ) ^ (- 1 / 2 : ℝ) with hu
  have hu0 : ∀ N, 0 ≤ u N := fun N =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hu0)⟩
  have hfreq : ∀ k : ℕ, ∃ᶠ N in atTop, u N ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    rw [frequently_atTop]
    intro N₀
    obtain ⟨N, hN, hlt⟩ := hcore A hI hB (k + 1) (N₀ + 1)
    refine ⟨N, by omega, ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    show ((A ∩ Iio N).ncard : ℝ) * (N : ℝ) ^ (- 1 / 2 : ℝ) ≤ 1 / ((k : ℝ) + 1)
    rw [neg_div, Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.sqrt_pos.mpr hNpos) (by positivity), one_mul, mul_comm]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact_mod_cast hlt.le
  have hcob : IsCoboundedUnder (· ≥ ·) atTop u := by
    refine ⟨1, fun a ha => ?_⟩
    have ha' : ∀ᶠ N in atTop, a ≤ u N := ha
    obtain ⟨N, h1, h2⟩ := (ha'.and_frequently (hfreq 0)).exists
    simpa using h1.trans h2
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    rw [zero_add]
    exact (Filter.liminf_le_of_frequently_le (hfreq k) hbdd).trans hk.le
  · exact Filter.le_liminf_of_le hcob (Eventually.of_forall hu0)
