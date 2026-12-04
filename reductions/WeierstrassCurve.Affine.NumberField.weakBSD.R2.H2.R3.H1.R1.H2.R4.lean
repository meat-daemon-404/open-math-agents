import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1
import Mathlib

/-!
# Positivity of Parity-Twisted L-Function Ratio via Completed Functional Equation and Parity Conjecture

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2` (showing that
`((-1)^r * (L (1 - t) / L (1 + t))).re > 0` frequently as `t → 0⁺`, where `r = rank E(K)`)
to two classical theorems/conjectures:

- `H1` (Completed Hasse-Weil functional equation and non-vanishing along `1 + t`): for every
  elliptic curve `E / K` and meromorphic continuation `L`, there exist a completion factor
  `γ : ℂ → ℂ` (continuous and non-zero at `1`) and a root number `w ∈ {1, -1}` such that
  `γ (2 - z) * L (2 - z) = w * (γ z * L z)` on `𝓝[≠] 1`, and `L (1 + t) ≠ 0` eventually as
  `t → 0⁺`.
- `H2` (Parity Conjecture): the global root number `w` equals `(-1) ^ rank(E(K))`.

In `main`, evaluating the functional equation at `z = 1 + t` gives `L (1 - t) / L (1 + t) =
w * (γ (1 + t) / γ (1 - t))`, so multiplying by `(-1) ^ r = w` cancels `w ^ 2 = 1` and yields
`γ (1 + t) / γ (1 - t) → γ 1 / γ 1 = 1` as `t → 0⁺`, whose real part is eventually positive.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R4

open Filter Topology WeierstrassCurve

/-- Completed Hasse-Weil functional equation `γ (2 - z) * L (2 - z) = w * (γ z * L z)` near
`1` with `γ` continuous and non-zero at `1`, `w ∈ {1, -1}`, and `L (1 + t) ≠ 0` as `t → 0⁺`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ (γ : ℂ → ℂ) (w : ℤ),
      (w = 1 ∨ w = -1) ∧ ContinuousAt γ 1 ∧ γ 1 ≠ 0 ∧
      (∀ᶠ z : ℂ in 𝓝[≠] 1, γ (2 - z) * L (2 - z) = (w : ℂ) * (γ z * L z)) ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, L (1 + (t : ℂ)) ≠ 0)

/-- Parity Conjecture: the global root number `w` in the completed functional equation
equals `(-1) ^ rank(E(K))`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ (γ : ℂ → ℂ) (w : ℤ),
      (w = 1 ∨ w = -1) → ContinuousAt γ 1 → γ 1 ≠ 0 →
      (∀ᶠ z : ℂ in 𝓝[≠] 1, γ (2 - z) * L (2 - z) = (w : ℂ) * (γ z * L z)) →
      (w : ℂ) = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  obtain ⟨γ, w, hw, hγ_cont, hγ_ne, hfe, hL_nz⟩ := h1 K E L hL
  have hparity : (w : ℂ) = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) :=
    h2 K E L hL γ w hw hγ_cont hγ_ne hfe
  have hw_sq : (w : ℂ) ^ 2 = 1 := by
    rcases hw with rfl | rfl <;> norm_num
  have hplus_punc : Tendsto (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto (0 : ℝ))
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hplus_nhds : Tendsto (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin hplus_punc
  have hminus_nhds : Tendsto (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using tendsto_const_nhds.sub (Complex.continuous_ofReal.tendsto (0 : ℝ))
    exact h0.mono_left nhdsWithin_le_nhds
  have hfe_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      γ (1 - (t : ℂ)) * L (1 - (t : ℂ)) = (w : ℂ) * (γ (1 + (t : ℂ)) * L (1 + (t : ℂ))) := by
    filter_upwards [hplus_punc.eventually hfe] with t ht
    have h2 : (2 : ℂ) - (1 + (t : ℂ)) = 1 - (t : ℂ) := by ring
    simpa [h2] using ht
  have hγ_minus_nz : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ (1 - (t : ℂ)) ≠ 0 :=
    hminus_nhds.eventually (hγ_cont.eventually_ne hγ_ne)
  have hratio_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ((-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)) * (L (1 - (t : ℂ)) / L (1 + (t : ℂ))) =
        γ (1 + (t : ℂ)) / γ (1 - (t : ℂ)) := by
    filter_upwards [hfe_t, hγ_minus_nz, hL_nz] with t hft hgnz hLnz
    rw [← hparity]
    have hLminus : L (1 - (t : ℂ)) = (w : ℂ) * (γ (1 + (t : ℂ)) * L (1 + (t : ℂ))) / γ (1 - (t : ℂ)) :=
      eq_div_of_mul_eq hgnz (by simpa [mul_comm] using hft)
    rw [hLminus]
    field_simp [hgnz, hLnz]
    rw [hw_sq, one_mul]
  have hγ_ratio_t : Tendsto (fun t : ℝ ↦ γ (1 + (t : ℂ)) / γ (1 - (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hnum : Tendsto (fun t : ℝ ↦ γ (1 + (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (γ 1)) :=
      hγ_cont.tendsto.comp hplus_nhds
    have hden : Tendsto (fun t : ℝ ↦ γ (1 - (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (γ 1)) :=
      hγ_cont.tendsto.comp hminus_nhds
    have hdiv := hnum.div hden hγ_ne
    rw [div_self hγ_ne] at hdiv
    exact hdiv
  have hre_t : Tendsto (fun t : ℝ ↦ (γ (1 + (t : ℂ)) / γ (1 - (t : ℂ))).re) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hcomp := (Complex.continuous_re.tendsto (1 : ℂ)).comp hγ_ratio_t
    simpa [Function.comp_def] using hcomp
  have hpos_γ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < (γ (1 + (t : ℂ)) / γ (1 - (t : ℂ))).re :=
    hre_t.eventually (Ioi_mem_nhds zero_lt_one)
  apply Filter.Eventually.frequently
  filter_upwards [hratio_eq, hpos_γ] with t hreq hpos
  rwa [hreq]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R4
