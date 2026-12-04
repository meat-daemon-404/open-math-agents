import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3
import Mathlib

/-!
# Meromorphic Continuation over CM Fields Split by Integrality of the j-Invariant

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H3` (meromorphic continuation of
`E.LSeries` for every elliptic curve `E` over a CM number field `K`) to two arithmetic
regimes distinguished by whether `E.j` is integral over `ℤ`:

- `H1` (Integral `j`-invariant, `IsIntegral ℤ E.j` — potentially good reduction everywhere,
  including all CM elliptic curves covered by Deuring's Hecke Grössencharacter theorem).
- `H2` (Non-integral `j`-invariant, `¬IsIntegral ℤ E.j` — non-CM curves with multiplicative
  reduction at some finite place, covered by the 10-author potential automorphy theorem
  of Allen-Calegari-Caraiani-Gee-Helm-Le Hung-Newton-Scholze-Taylor-Thorne).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H3_R2

open NumberField WeierstrassCurve HasseWeil

/-- Meromorphic continuation over CM fields for elliptic curves with integral `j`-invariant
(potentially good reduction everywhere, including all CM curves). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    IsIntegral ℤ E.j →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

/-- Meromorphic continuation over CM fields for elliptic curves with non-integral
`j`-invariant (non-CM curves with multiplicative reduction at some finite place). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬IsIntegral ℤ E.j →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H3 := by
  intro h1 h2 K _ _ _ _ E _
  by_cases hj : IsIntegral ℤ E.j
  · exact h1 K E hj
  · exact h2 K E hj

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H3_R2
