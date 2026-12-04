import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1
import Mathlib

/-!
# Symmetry of Second Log-Derivative at s = 1 via Completed Functional Equation

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H2` (showing that for
the non-vanishing analytic factor `G` in `F z = (z - 1) ^ n * G z` near `1`,
`deriv (logDeriv G) z = deriv (logDeriv G) (2 - z)` frequently on `𝓝[≠] 1`) to the
exponentially scaled functional equation of `F(s) = L(E/K, s) * Gammaℂ(s)^d` split by
integrality of `E.j`:

- `H1` (Functional equation of `F` for curves with integral `j`-invariant, `IsIntegral ℤ E.j`):
  there exist `a : ℂ` and `w ≠ 0` such that `F (2 - z) = w * exp (a * (1 - z)) * F z` near `1`.
- `H2` (Functional equation of `F` for curves with non-integral `j`-invariant, `¬IsIntegral ℤ E.j`):
  there exist `a : ℂ` and `w ≠ 0` such that `F (2 - z) = w * exp (a * (1 - z)) * F z` near `1`.

In `main`, cancelling `(z - 1) ^ n` gives `G (2 - z) = ((-1) ^ n * w) * exp (a * (1 - z)) * G z`
on `𝓝 1`. Differentiating logarithmically yields `-logDeriv G (2 - z) = -a + logDeriv G z`
locally near `1`, and differentiating once more cancels the constant `-a` and sign `-1` to
give `deriv (logDeriv G) z = deriv (logDeriv G) (2 - z)` eventually (hence frequently) on `𝓝[≠] 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R3

open Filter Topology WeierstrassCurve

/-- Exponentially scaled functional equation of `F(s) = L(E/K, s) * Gammaℂ(s)^d` near `s = 1`
for elliptic curves with integral `j`-invariant (`IsIntegral ℤ E.j`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F : ℂ → ℂ),
    IsIntegral ℤ E.j →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    ∃ (a w : ℂ), w ≠ 0 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), F (2 - z) = w * Complex.exp (a * (1 - z)) * F z

/-- Exponentially scaled functional equation of `F(s) = L(E/K, s) * Gammaℂ(s)^d` near `s = 1`
for elliptic curves with non-integral `j`-invariant (`¬IsIntegral ℤ E.j`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F : ℂ → ℂ),
    ¬IsIntegral ℤ E.j →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    ∃ (a w : ℂ), w ≠ 0 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), F (2 - z) = w * Complex.exp (a * (1 - z)) * F z

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ F G n hF_an hF_eq hG_an hG_ne hFG
  have hfe_ex : ∃ (a w : ℂ), w ≠ 0 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), F (2 - z) = w * Complex.exp (a * (1 - z)) * F z := by
    by_cases hj : IsIntegral ℤ E.j
    · exact h1 K E F hj hF_an hF_eq
    · exact h2 K E F hj hF_an hF_eq
  obtain ⟨a, w, hw_ne, hfe⟩ := hfe_ex
  have hsub_t : Tendsto (fun z : ℂ ↦ (2 : ℂ) - z) (𝓝 (1 : ℂ)) (𝓝 (1 : ℂ)) := by
    have hc : Continuous (fun z : ℂ ↦ (2 : ℂ) - z) := continuous_const.sub continuous_id
    simpa [show (2 : ℂ) - 1 = 1 by norm_num] using hc.tendsto 1
  have hFG_sub : ∀ᶠ z in 𝓝 (1 : ℂ), F (2 - z) = ((2 - z) - 1) ^ n * G (2 - z) :=
    hsub_t.eventually hFG
  set c : ℂ := (-1 : ℂ) ^ n * w
  have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num)) hw_ne
  have hG_fe_punc : ∀ᶠ z in 𝓝[≠] (1 : ℂ), G (2 - z) = c * Complex.exp (a * (1 - z)) * G z := by
    filter_upwards [nhdsWithin_le_nhds hfe, nhdsWithin_le_nhds hFG,
      nhdsWithin_le_nhds hFG_sub, self_mem_nhdsWithin] with z hfez hfgz hfgsub hz1
    rw [hfgsub, hfgz] at hfez
    have h2z : (2 : ℂ) - z - 1 = -(z - 1) := by ring
    rw [h2z, neg_pow] at hfez
    have hpow_ne : (z - 1) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hz1)
    have hsign_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    apply mul_left_cancel₀ hpow_ne
    apply mul_left_cancel₀ hsign_ne
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-1 : ℂ) ^ n * ((z - 1) ^ n * G (2 - z))
          = (-1 : ℂ) ^ n * (z - 1) ^ n * G (2 - z) := by ring
      _ = w * Complex.exp (a * (1 - z)) * ((z - 1) ^ n * G z) := hfez
      _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (w * Complex.exp (a * (1 - z)) * ((z - 1) ^ n * G z)) := by
            rw [hsq, one_mul]
      _ = (-1 : ℂ) ^ n * ((z - 1) ^ n * (c * Complex.exp (a * (1 - z)) * G z)) := by
            simp only [c]; ring
  have hG_nz : ∀ᶠ z in 𝓝 (1 : ℂ), G z ≠ 0 := hG_an.continuousAt.eventually_ne hG_ne
  have hG_sub_nz : ∀ᶠ z in 𝓝 (1 : ℂ), G (2 - z) ≠ 0 := hsub_t.eventually hG_nz
  have hG_diff : ∀ᶠ z in 𝓝 (1 : ℂ), DifferentiableAt ℂ G z :=
    hG_an.eventually_analyticAt.mono fun _ hw ↦ hw.differentiableAt
  have hG_sub_diff : ∀ᶠ z in 𝓝 (1 : ℂ), DifferentiableAt ℂ G (2 - z) :=
    hsub_t.eventually hG_diff
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hG_fe_loc : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
      (fun w ↦ G (2 - w)) =ᶠ[𝓝 z] (fun w ↦ c * Complex.exp (a * (1 - w)) * G w) := by
    have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), ∀ᶠ w in 𝓝[{(1 : ℂ)}ᶜ] z,
        G (2 - w) = c * Complex.exp (a * (1 - w)) * G w :=
      eventually_eventually_nhdsWithin.mpr hG_fe_punc
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz1
    rwa [hopen.nhdsWithin_eq hz1] at hz
  have hlog_eq : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
      -(logDeriv G (2 - z)) = -a + logDeriv G z := by
    filter_upwards [hG_fe_punc, hG_fe_loc, nhdsWithin_le_nhds hG_nz, nhdsWithin_le_nhds hG_sub_nz,
      nhdsWithin_le_nhds hG_diff, nhdsWithin_le_nhds hG_sub_diff] with z hfz hloc hgnz hgsubnz hgd hgsubd
    have hlhs_hd : HasDerivAt (fun w : ℂ ↦ G (2 - w)) (deriv G (2 - z) * (-1)) z := by
      have hsub_hd : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) - w) (-1) z := (hasDerivAt_id z).const_sub (2 : ℂ)
      exact hgsubd.hasDerivAt.comp z hsub_hd
    have hexp_hd : HasDerivAt (fun w : ℂ ↦ c * Complex.exp (a * (1 - w)))
        (c * (Complex.exp (a * (1 - z)) * (a * (-1)))) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ a * (1 - w)) (a * (-1)) z := by
        have h10 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - w) (-1) z := (hasDerivAt_id z).const_sub (1 : ℂ)
        exact h10.const_mul a
      exact (h1.cexp).const_mul c
    have hrhs_hd : HasDerivAt (fun w : ℂ ↦ c * Complex.exp (a * (1 - w)) * G w)
        ((c * (Complex.exp (a * (1 - z)) * (a * (-1)))) * G z +
          (c * Complex.exp (a * (1 - z))) * deriv G z) z :=
      hexp_hd.mul hgd.hasDerivAt
    have hderiv_eq : deriv G (2 - z) * (-1) =
        (c * (Complex.exp (a * (1 - z)) * (a * (-1)))) * G z +
          (c * Complex.exp (a * (1 - z))) * deriv G z := by
      rw [← hlhs_hd.deriv, hloc.deriv_eq, hrhs_hd.deriv]
    rw [logDeriv_apply, logDeriv_apply, hfz]
    have hexp_ne : Complex.exp (a * (1 - z)) ≠ 0 := Complex.exp_ne_zero _
    have hmul_ne : c * Complex.exp (a * (1 - z)) * G z ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc_ne hexp_ne) hgnz
    have hderiv_neg : -(deriv G (2 - z)) = deriv G (2 - z) * (-1) := by ring
    rw [← neg_div, hderiv_neg, hderiv_eq]
    field_simp [hc_ne, hexp_ne, hgnz]
  have hlog_an : AnalyticAt ℂ (logDeriv G) 1 := by
    have hfun : logDeriv G = fun z ↦ deriv G z / G z := funext fun z ↦ logDeriv_apply G z
    rw [hfun]
    exact hG_an.deriv.div hG_an hG_ne
  have hlog_diff : ∀ᶠ z in 𝓝 (1 : ℂ), DifferentiableAt ℂ (logDeriv G) z :=
    hlog_an.eventually_analyticAt.mono fun _ hw ↦ hw.differentiableAt
  have hlog_sub_diff : ∀ᶠ z in 𝓝 (1 : ℂ), DifferentiableAt ℂ (logDeriv G) (2 - z) :=
    hsub_t.eventually hlog_diff
  have hlog_loc : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
      (fun w ↦ -(logDeriv G (2 - w))) =ᶠ[𝓝 z] (fun w ↦ -a + logDeriv G w) := by
    have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), ∀ᶠ w in 𝓝[{(1 : ℂ)}ᶜ] z,
        -(logDeriv G (2 - w)) = -a + logDeriv G w :=
      eventually_eventually_nhdsWithin.mpr hlog_eq
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz1
    rwa [hopen.nhdsWithin_eq hz1] at hz
  apply Filter.Eventually.frequently
  filter_upwards [hlog_loc, nhdsWithin_le_nhds hlog_diff, nhdsWithin_le_nhds hlog_sub_diff] with z hloc hld hlsubd
  have hlhs_hd : HasDerivAt (fun w : ℂ ↦ -(logDeriv G (2 - w))) (-(deriv (logDeriv G) (2 - z) * (-1))) z := by
    have hsub_hd : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) - w) (-1) z := (hasDerivAt_id z).const_sub (2 : ℂ)
    exact (hlsubd.hasDerivAt.comp z hsub_hd).neg
  have hrhs_hd : HasDerivAt (fun w : ℂ ↦ -a + logDeriv G w) (deriv (logDeriv G) z) z :=
    hld.hasDerivAt.const_add (-a)
  have heq : -(deriv (logDeriv G) (2 - z) * (-1)) = deriv (logDeriv G) z := by
    rw [← hlhs_hd.deriv, hloc.deriv_eq, hrhs_hd.deriv]
  simpa using heq.symm

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R3
