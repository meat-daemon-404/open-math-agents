import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1
import Mathlib

lemma key359 (f L g M c : ℝ) (hL : 0 < L) (hg : 0 ≤ g) (hc : 0 < c) (hMc : 1 ≤ c * M)
    (h : |f * L - g| * M ≤ g) : |f - g / L| ≤ c * |g / L| := by
  rw [show f - g / L = (f * L - g) / L by field_simp, abs_div, abs_div, abs_of_nonneg hg,
    ← mul_div_assoc, abs_of_pos hL, div_le_div_iff_of_pos_right hL]
  nlinarith [mul_le_mul_of_nonneg_left hMc (abs_nonneg (f * L - g)),
    mul_le_mul_of_nonneg_left h hc.le]

theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1.H1 := by
  rintro h A ⟨h0, hmono, hleast⟩
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  have hpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  obtain ⟨K0, hK⟩ := h A h0 hmono (by
    intro j
    obtain ⟨hmem, hlb⟩ := hleast j
    refine ⟨fun a b _ hbj => hmem.2 a b (fun x hx => ?_), fun m hm1 hm2 => ?_⟩
    · exact Finset.mem_Iic.mpr ((Finset.mem_Icc.mp hx).2.trans hbj)
    · by_contra! hne
      refine absurd (hlb ⟨hm1, fun a b hsub => ?_⟩) (not_le.mpr hm2)
      by_cases hab : a ≤ b
      · exact hne a b hab (Finset.mem_Iic.mp (hsub (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)))
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        omega) M (Nat.succ_le_of_lt (by exact_mod_cast hpos))
  have hlog : Filter.Tendsto (fun k : ℕ => Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop K0, hlog.eventually (Filter.eventually_gt_atTop 1)]
    with k hk hlogk
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact key359 _ _ _ _ c (Real.log_pos hlogk) (by positivity) hc
    ((div_lt_iff₀' hc).mp hM).le (hK k hk)
