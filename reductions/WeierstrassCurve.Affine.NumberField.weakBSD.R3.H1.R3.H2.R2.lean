import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3
import Mathlib

/-!
# Meromorphic Continuation over Totally Real Fields Split into Degree 1 and Higher Degree

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H2` (meromorphic continuation of
`E.LSeries` for every elliptic curve `E` over a totally real number field `K`) to the two
landmark regimes:

- `H1` (Degree-1 totally real fields, `Module.finrank ℚ K = 1`): unconditional modularity
  over `ℚ` (Wiles / Breuil-Conrad-Diamond-Taylor).
- `H2` (Higher-degree totally real fields, `2 ≤ Module.finrank ℚ K`): potential automorphy
  and Brauer induction over totally real fields (Taylor / Barnet-Lamb-Gee-Geraghty-Taylor).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H2_R2

open NumberField WeierstrassCurve HasseWeil

/-- Unconditional modularity / meromorphic continuation for degree-1 totally real number
fields (`K ≃+* ℚ`, Wiles / BCDT). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

/-- Potential automorphy and Brauer induction for higher-degree totally real number fields
(`2 ≤ Module.finrank ℚ K`, Taylor / BLGGT). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H2 := by
  intro h1 h2 K _ _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hdeg1 : Module.finrank ℚ K = 1
  · exact h1 K E hdeg1
  · have hdeg2 : 2 ≤ Module.finrank ℚ K := by omega
    exact h2 K E hdeg2

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H2_R2
