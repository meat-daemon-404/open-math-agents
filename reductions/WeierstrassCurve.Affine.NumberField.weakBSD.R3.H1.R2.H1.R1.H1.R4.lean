import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1
import Mathlib

/-!
# Half-Plane Meromorphic Continuation and Right-Half-Plane Holomorphy via Global Hasse-Weil Continuation

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1` (producing `G`
meromorphic on `{z | 1/2 < z.re}` and analytic on `{z | 3/2 < z.re}` agreeing with
`E.LSeries` on `{z | 3/2 < z.re}`) to two canonical properties:

- `H1` (Global Hasse-Weil meromorphic continuation): `E.LSeries` admits a global meromorphic
  continuation `G : ℂ → ℂ` (`HasseWeil.HasMeromorphicContinuation E G`).
- `H2` (Holomorphy on the Dirichlet convergence half-plane `{z | 3/2 < z.re}`): any global
  meromorphic continuation `G` of `E.LSeries` is analytic on `{z | 3/2 < z.re}`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R4

open WeierstrassCurve

/-- Global Hasse-Weil meromorphic continuation of `E.LSeries` on `ℂ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E G

/-- Holomorphy of `E.LSeries` on the half-plane of absolute convergence `{z | 3/2 < z.re}`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (G : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E G →
    AnalyticOnNhd ℂ G {z | 3/2 < z.re}

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨G, hG⟩ := h1 K E
  refine ⟨G, fun z _ ↦ hG.1 z, h2 K E G hG, hG.2⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R4
