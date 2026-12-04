import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2
import Mathlib

/-!
# Completed L-Function Continuation for Degree-1 Number Fields via Modularity over Q

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H1` (producing an
analytic function `F` on `{s | 1 / 2 < s.re}` with `F s * (Gammaℂ s)⁻¹ = E.LSeries s` on
`{s | 3 / 2 < s.re}` when `Module.finrank ℚ K = 1`) to two canonical hypotheses:

- `H1` (Modularity / analytic continuation of `E₀.LSeries` over `ℚ`, Wiles / BCDT): every
  elliptic curve `E₀ / ℚ` admits an analytic function `L` on `{s | 1 / 2 < s.re}` agreeing
  with `E₀.LSeries` on `{s | 3 / 2 < s.re}`.
- `H2` (Degree-1 L-series transport to `ℚ`): every elliptic curve `E / K` over a number
  field with `Module.finrank ℚ K = 1` has the same L-series on `{s | 3 / 2 < s.re}` as an
  elliptic curve `E₀ / ℚ`.

In `main`, we define `F s := L s * Complex.Gammaℂ s`, prove `AnalyticOnNhd ℂ F {s | 1/2 < s.re}`
from analyticity of `Complex.Gammaℂ` on `{s | 0 < s.re}`, and cancel `Complex.Gammaℂ s ≠ 0`
on `{s | 3 / 2 < s.re}`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H1_R2

open WeierstrassCurve

private lemma analyticOnNhd_Gammaℂ_halfPlane :
    AnalyticOnNhd ℂ Complex.Gammaℂ {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hopen
  have hs0 : (0 : ℝ) < s.re := lt_trans (by norm_num) hs
  have hdiff : DifferentiableAt ℂ Complex.Gammaℂ s := by
    unfold Complex.Gammaℂ
    have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-z)) s :=
      (differentiableAt_const _).cpow differentiableAt_id.neg
        (Or.inl (by
          change (0 : ℝ) < (2 * (Real.pi : ℂ)).re
          simp [Real.pi_pos]))
    have hgam : DifferentiableAt ℂ Complex.Gamma s :=
      Complex.differentiableAt_Gamma s (fun m ↦ by
        intro hm
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        linarith)
    exact ((differentiableAt_const (2 : ℂ)).mul hpow).mul hgam
  exact hdiff.differentiableWithinAt

/-- Modularity / analytic continuation of Hasse-Weil L-series over `ℚ` (Wiles / BCDT):
every elliptic curve `E₀ / ℚ` admits an analytic continuation `L` on `{s | 1 / 2 < s.re}`. -/
def H1 : Prop :=
  ∀ (E₀ : WeierstrassCurve.Affine ℚ) [E₀.IsElliptic],
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = E₀.LSeries s

/-- Degree-1 L-series transport to `ℚ`: every elliptic curve `E / K` with `Module.finrank ℚ K = 1`
has the same L-series on `{s | 3 / 2 < s.re}` as an elliptic curve `E₀ / ℚ`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ E₀ : WeierstrassCurve.Affine ℚ, E₀.IsElliptic ∧
      ∀ s : ℂ, 3 / 2 < s.re → E.LSeries s = E₀.LSeries s

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2.H1 := by
  intro h1 h2 K _ _ _ E _ hdeg
  obtain ⟨E₀, hE₀, hEq⟩ := h2 K E hdeg
  have : E₀.IsElliptic := hE₀
  obtain ⟨L, hL_an, hL_eq⟩ := h1 E₀
  refine ⟨fun s ↦ L s * Complex.Gammaℂ s, hL_an.mul analyticOnNhd_Gammaℂ_halfPlane, ?_⟩
  intro s hs
  rw [hdeg, pow_one, mul_assoc]
  have hgam_ne : Complex.Gammaℂ s ≠ 0 := by
    unfold Complex.Gammaℂ
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by
        have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
        exact_mod_cast ne_of_gt hpi)]
      exact Complex.exp_ne_zero _
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    exact mul_ne_zero (mul_ne_zero h2 hpow) hG
  rw [mul_inv_cancel₀ hgam_ne, mul_one, hL_eq s hs, hEq s hs]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H1_R2
