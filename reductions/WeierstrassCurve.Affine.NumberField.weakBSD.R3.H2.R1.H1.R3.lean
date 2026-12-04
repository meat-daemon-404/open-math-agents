import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1
import Mathlib

/-!
# Functional Equation Ratio via Completed Hasse-Weil L-Function and Parity Conjecture

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H1` (producing a continuous
functional-equation factor `u` with `u 1 = (-1)^(rank E(K))` and `L (2 - z) = u z * L z`
near `1`) to two classical statements in arithmetic geometry:

- `H1` (Functional equation of the completed Hasse-Weil L-function): for every elliptic curve
  `E / K` and meromorphic continuation `L`, there exist a completion factor `γ : ℂ → ℂ`
  (continuous and non-vanishing at `1`) and a global root number `w ∈ {1, -1}` such that
  `γ (2 - z) * L (2 - z) = w * (γ z * L z)` on a punctured neighborhood of `1`.
- `H2` (Parity Conjecture): the global root number `w` in the completed functional equation
  equals `(-1) ^ Module.finrank ℤ E.Point`.

In `main`, we set `u z := (w : ℂ) * γ z / γ (2 - z)`, verify continuity at `1`, evaluate
`u 1 = w = (-1) ^ rank`, and divide by `γ (2 - z) ≠ 0` on a punctured neighborhood of `1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R3

open Filter Topology WeierstrassCurve

/-- Functional equation of the completed Hasse-Weil L-function `Λ(z) = γ(z) L(z)` with
completion factor `γ` continuous and non-zero at `1` and global root number `w ∈ {1, -1}`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ (γ : ℂ → ℂ) (w : ℤ),
      (w = 1 ∨ w = -1) ∧ ContinuousAt γ 1 ∧ γ 1 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), γ (2 - z) * L (2 - z) = (w : ℂ) * (γ z * L z)

/-- Parity Conjecture: the global root number `w` in the completed functional equation
equals `(-1) ^ rank(E(K))`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ (γ : ℂ → ℂ) (w : ℤ),
      (w = 1 ∨ w = -1) → ContinuousAt γ 1 → γ 1 ≠ 0 →
      (∀ᶠ z in 𝓝[≠] (1 : ℂ), γ (2 - z) * L (2 - z) = (w : ℂ) * (γ z * L z)) →
      (w : ℂ) = (-1 : ℂ) ^ Module.finrank ℤ E.Point

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L hL
  obtain ⟨γ, w, hw, hγ_cont, hγ_ne, hfe⟩ := h1 K E L hL
  have hparity : (w : ℂ) = (-1 : ℂ) ^ Module.finrank ℤ E.Point :=
    h2 K E L hL γ w hw hγ_cont hγ_ne hfe
  have hsub_cont : ContinuousAt (fun z : ℂ ↦ 2 - z) 1 :=
    continuousAt_const.sub continuousAt_id
  have hsub_val : (2 : ℂ) - 1 = 1 := by norm_num
  have hγ_sub_cont : ContinuousAt (fun z : ℂ ↦ γ (2 - z)) 1 :=
    (by simpa [hsub_val] using hγ_cont : ContinuousAt γ (2 - 1)).comp hsub_cont
  have hγ_sub_ne1 : γ (2 - 1) ≠ 0 := by simpa [hsub_val] using hγ_ne
  refine ⟨fun z ↦ (w : ℂ) * γ z / γ (2 - z), ?_, ?_, ?_⟩
  · exact (continuousAt_const.mul hγ_cont).div hγ_sub_cont hγ_sub_ne1
  · simp [hsub_val, mul_div_cancel_right₀ _ hγ_ne, hparity]
  · have hne_nhds : ∀ᶠ z in 𝓝 (1 : ℂ), γ (2 - z) ≠ 0 :=
      hγ_sub_cont.eventually_ne hγ_sub_ne1
    have hne_punc : ∀ᶠ z in 𝓝[≠] (1 : ℂ), γ (2 - z) ≠ 0 :=
      nhdsWithin_le_nhds hne_nhds
    filter_upwards [hfe, hne_punc] with z hz hne
    have hmul : L (2 - z) = ((w : ℂ) * (γ z * L z)) / γ (2 - z) :=
      eq_div_of_mul_eq hne (by simpa [mul_comm] using hz)
    rw [hmul]
    ring

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R3
