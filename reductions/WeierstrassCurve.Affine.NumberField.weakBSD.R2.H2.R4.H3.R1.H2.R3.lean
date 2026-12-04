import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1
import Mathlib

/-!
# Positive Analytic Rank Lower Bound Split into Rank 1 and Higher Rank

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R1.H2` (showing that for
every elliptic curve `E / K` over a number field with positive analytic rank `m > 0`,
`m ≤ Module.finrank ℤ E.Point`) to the two distinct mathematical regimes:

- `H1` (Analytic rank `1` — Gross-Zagier / Yuan-Zhang-Zhang regime): when
  `meromorphicOrderAt L 1 = 1`, `1 ≤ Module.finrank ℤ E.Point`.
- `H2` (Higher analytic rank `m ≥ 2` — open higher-rank BSD lower bound): when `2 ≤ m` and
  `meromorphicOrderAt L 1 = m`, `m ≤ Module.finrank ℤ E.Point`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1_H2_R3

open WeierstrassCurve

/-- Analytic rank `1` implies Mordell-Weil rank at least `1` (Gross-Zagier / Yuan-Zhang-Zhang
regime over number fields). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (1 : WithTop ℤ) →
    (1 : ℤ) ≤ (Module.finrank ℤ E.Point : ℤ)

/-- Higher analytic rank `m ≥ 2` implies Mordell-Weil rank at least `m`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, 2 ≤ m → meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    m ≤ (Module.finrank ℤ E.Point : ℤ)

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL m hm hord
  by_cases hm1 : m = 1
  · subst hm1
    exact h1 K E L hL hord
  · have hm2 : 2 ≤ m := by omega
    exact h2 K E L hL m hm2 hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1_H2_R3
