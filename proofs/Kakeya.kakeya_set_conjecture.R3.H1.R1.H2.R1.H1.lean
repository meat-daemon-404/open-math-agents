import OMAReductions.R_Kakeya_kakeya_set_conjecture_R3_H1_R1_H2_R1

-- Credit: @GusEllerm
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354462

/-
# Measurability of the Kakeya maximal function on compactly supported continuous functions

Proves `OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1_H2_R1.H1`: for every continuous
function `f : EuclideanSpace ℝ (Fin n) → ℂ`, the Kakeya maximal function
`ω ↦ ⨆ x, (∫⁻ y in tube x ω δ, ‖f y‖ₑ) / volume (tube x ω δ)` is measurable (hence
`AEStronglyMeasurable` with respect to the spherical measure).

By translation invariance of Lebesgue measure, `volume (tube x ω δ) = volume (tube 0 ω δ)`
is independent of `x`, so the denominator pulls out of the supremum. For any
`g : EuclideanSpace ℝ (Fin n) → ENNReal` and any fixed `x`, the map
`ω ↦ ∫⁻ y in tube x ω δ, g y` is lower semicontinuous via monotone exhaustion by inner
tubes of radii `δ - 1 / (k + 1)`. Taking the supremum over `x` preserves lower
semicontinuity, hence measurability, for the numerator; taking `g = 1` and `x = 0` gives
lower semicontinuity, hence measurability, for the denominator.
-/

namespace OMA.P_Kakeya_kakeya_set_conjecture_R3_H1_R1_H2_R1_H1

open MeasureTheory Set
open scoped ENNReal

private def tube {n : ℕ} (x ω : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) r

private lemma volume_tube_eq_zero {n : ℕ} (x ω : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    volume (tube x ω δ) = volume (tube 0 ω δ) := by
  have hpre : tube x ω δ = (fun y => y + (-x)) ⁻¹' tube 0 ω δ := by
    ext y
    simp only [tube, mem_preimage, mem_iUnion, Metric.mem_ball, dist_eq_norm, zero_add]
    refine exists_congr fun t => exists_congr fun _ => ?_
    have heq : y + -x - t • ω = y - (x + t • ω) := by abel
    rw [heq]
  rw [hpre, measure_preimage_add_right]

private lemma lowerSemicontinuous_lintegral_tube {n : ℕ} (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    LowerSemicontinuous (fun ω => ∫⁻ y in tube x ω δ, g y) := by
  intro ω₀ c hc
  let r : ℕ → ℝ := fun k => δ - 1 / ((k : ℝ) + 1)
  have hr_lt (k : ℕ) : r k < δ := sub_lt_self _ (by positivity)
  have hmono : Monotone (fun k => tube x ω₀ (r k)) := by
    intro i j hij y hy
    simp only [tube, mem_iUnion, Metric.mem_ball] at hy ⊢
    obtain ⟨t, ht, h⟩ := hy
    have hr : r i ≤ r j := by
      dsimp only [r]
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 1)) δ
    exact ⟨t, ht, h.trans_le hr⟩
  have hUnion : tube x ω₀ δ = ⋃ k : ℕ, tube x ω₀ (r k) := by
    ext y
    simp only [tube, mem_iUnion, Metric.mem_ball]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨k, t, ht, by dsimp only [r]; linarith⟩
    · rintro ⟨k, t, ht, h⟩
      exact ⟨t, ht, h.trans (hr_lt k)⟩
  have hsup_eq : ∫⁻ y in tube x ω₀ δ, g y = ⨆ k : ℕ, ∫⁻ y in tube x ω₀ (r k), g y := by
    rw [hUnion]
    exact setLIntegral_iUnion_of_directed g hmono.directed_le
  dsimp only at hc
  rw [gt_iff_lt, hsup_eq, lt_iSup_iff] at hc
  obtain ⟨k, hk⟩ := hc
  have hε : 0 < δ - r k := sub_pos.mpr (hr_lt k)
  filter_upwards [Metric.ball_mem_nhds ω₀ (by linarith : 0 < 2 * (δ - r k))] with ω hω
  have hsub : tube x ω₀ (r k) ⊆ tube x ω δ := by
    intro y hy
    simp only [tube, mem_iUnion, Metric.mem_ball] at hy ⊢
    obtain ⟨t, ht, hdist⟩ := hy
    refine ⟨t, ht, ?_⟩
    have htr := dist_triangle y (x + t • ω₀) (x + t • ω)
    have hshift : dist (x + t • ω₀) (x + t • ω) = |t| * dist ω₀ ω := by
      rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
    have htabs : |t| ≤ 1 / 2 := abs_le.mpr ⟨ht.1, ht.2⟩
    have hdistω : dist ω₀ ω < 2 * (δ - r k) := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hω
    have hprod : |t| * dist ω₀ ω ≤ (1 / 2) * dist ω₀ ω :=
      mul_le_mul_of_nonneg_right htabs dist_nonneg
    linarith
  exact lt_of_lt_of_le hk (lintegral_mono_set hsub)

theorem main : OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1_H2_R1.H1 := by
  intro n _ δ _ _ f _ _
  have hnum_lsc :
      LowerSemicontinuous (fun ω : EuclideanSpace ℝ (Fin n) =>
        ⨆ x : EuclideanSpace ℝ (Fin n), ∫⁻ y in tube x ω δ, ‖f y‖ₑ) :=
    lowerSemicontinuous_iSup fun x =>
      lowerSemicontinuous_lintegral_tube δ x fun y => ‖f y‖ₑ
  have hden_lsc :
      LowerSemicontinuous (fun ω : EuclideanSpace ℝ (Fin n) => volume (tube 0 ω δ)) := by
    have h := lowerSemicontinuous_lintegral_tube δ (0 : EuclideanSpace ℝ (Fin n))
      (fun _ => (1 : ℝ≥0∞))
    simpa only [setLIntegral_one] using h
  have hmeas : Measurable (fun ω : EuclideanSpace ℝ (Fin n) =>
      (⨆ x : EuclideanSpace ℝ (Fin n), ∫⁻ y in tube x ω δ, ‖f y‖ₑ) /
        volume (tube 0 ω δ)) :=
    hnum_lsc.measurable.div hden_lsc.measurable
  have heq :
      (fun ω : EuclideanSpace ℝ (Fin n) => ⨆ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ y in ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ, ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) =
      (fun ω : EuclideanSpace ℝ (Fin n) =>
        (⨆ x : EuclideanSpace ℝ (Fin n), ∫⁻ y in tube x ω δ, ‖f y‖ₑ) /
          volume (tube 0 ω δ)) := by
    ext ω
    change (⨆ x, (∫⁻ y in tube x ω δ, ‖f y‖ₑ) / volume (tube x ω δ)) = _
    simp_rw [volume_tube_eq_zero]
    rw [ENNReal.iSup_div]
  rw [heq]
  exact hmeas.stronglyMeasurable.aestronglyMeasurable

end OMA.P_Kakeya_kakeya_set_conjecture_R3_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1_H2_R1.H1 :=
  OMA.P_Kakeya_kakeya_set_conjecture_R3_H1_R1_H2_R1_H1.main
