import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1
import Mathlib

/-!
# Quadratic Twist Meromorphic Continuation via Artin L-Series Factorization and Quotient

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2` (producing
meromorphic continuations `L₁` of `A` and `L₂` of its quadratic twist `D` from a
meromorphic continuation `L` of the base change `A⁄F`) to two canonical hypotheses:

- `H1` (Artin factorization of Hasse-Weil L-series over quadratic extensions): for every
  quadratic extension `F / K` with `t² = d`, `¬IsSquare d`, and elliptic curve `A` with
  quadratic twist `D`, `(A⁄F).LSeries s = A.LSeries s * D.LSeries s` on `{s | 3 / 2 < s.re}`.
- `H2` (Base-curve meromorphic continuation and Euler-product non-vanishing): `A` admits a
  meromorphic continuation `L₁` which is non-zero on `{s | 3 / 2 < s.re}`.

In `main`, we set `L₂ := fun s ↦ L s / L₁ s`, deduce `Meromorphic L₂` from closure of
meromorphic functions under division, and verify `L₂ s = D.LSeries s` on `3 / 2 < s.re` by
cancelling `L₁ s = A.LSeries s ≠ 0` in the Artin factorization.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R4

open WeierstrassCurve

/-- Artin factorization of the Hasse-Weil L-series under quadratic base change on the
half-plane of absolute convergence `3 / 2 < s.re`. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
    let A : Affine K := ⟨0, 0, 0, a, b⟩
    let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
    A.IsElliptic → D.IsElliptic →
      ∀ s : ℂ, 3 / 2 < s.re → (A⁄F).LSeries s = A.LSeries s * D.LSeries s

/-- Meromorphic continuation of the base curve `A` together with non-vanishing on the
Euler-product convergence half-plane `3 / 2 < s.re`. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
    let A : Affine K := ⟨0, 0, 0, a, b⟩
    let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
    A.IsElliptic → D.IsElliptic →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (A⁄F) L) →
      ∃ L₁ : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation A L₁ ∧
        ∀ s : ℂ, 3 / 2 < s.re → L₁ s ≠ 0

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 K F _ _ _ _ _ _ _ _ _ _ a b d t hdeg hnsq ht ht2 A D hA hD hL_ex
  obtain ⟨L, hL⟩ := hL_ex
  obtain ⟨L₁, hL₁, hL₁_ne⟩ := h2 K F a b d t hdeg hnsq ht ht2 hA hD ⟨L, hL⟩
  have hfac := h1 K F a b d t hdeg hnsq ht ht2 hA hD
  refine ⟨L₁, fun s ↦ L s / L₁ s, hL₁, ?_, ?_⟩
  · intro z
    exact (hL.1 z).div (hL₁.1 z)
  · intro s hs
    have hne : L₁ s ≠ 0 := hL₁_ne s hs
    dsimp only
    rw [hL.2 s hs, hfac s hs, ← hL₁.2 s hs]
    exact mul_div_cancel_left₀ _ hne

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R4
