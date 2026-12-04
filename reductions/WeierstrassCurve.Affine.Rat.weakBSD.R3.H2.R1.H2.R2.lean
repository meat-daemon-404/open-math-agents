import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1
import Mathlib

/-!
# Analytic Rank 1 Point of Infinite Order Split by Integrality of the j-Invariant

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R1.H2` (producing a rational point of
infinite order on every elliptic curve `E / ℚ` with `meromorphicOrderAt L 1 = 1`) to two
arithmetic cases distinguished by the integrality of `E.j`:

- `H1` (Potentially good reduction everywhere, `∃ j₀ : ℤ, E.j = j₀` — includes all CM
  elliptic curves over `ℚ`): Gross-Zagier / Rubin-type construction of a non-torsion point.
- `H2` (Multiplicative reduction at some prime, `¬ ∃ j₀ : ℤ, E.j = j₀` — non-integral
  `j`-invariant): Gross-Zagier construction of a non-torsion Heegner point for non-CM curves
  with non-integral `j`-invariant.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R2

open WeierstrassCurve

/-- Analytic rank `1` implies a rational point of infinite order for elliptic curves over `ℚ`
with integral `j`-invariant (potentially good reduction everywhere, including all CM curves). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (∃ j₀ : ℤ, E.j = (j₀ : ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

/-- Analytic rank `1` implies a rational point of infinite order for elliptic curves over `ℚ`
with non-integral `j`-invariant (non-CM curves with multiplicative reduction at some prime). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (¬ ∃ j₀ : ℤ, E.j = (j₀ : ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1.H2 := by
  intro h1 h2 E _ L hL hord
  by_cases hj : ∃ j₀ : ℤ, E.j = (j₀ : ℚ)
  · exact h1 E L hj hL hord
  · exact h2 E L hj hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R2
