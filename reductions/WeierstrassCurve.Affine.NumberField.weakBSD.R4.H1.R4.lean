import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4
import Mathlib

/-!
# Hasse-Weil Meromorphic Continuation via Brauer Virtual-Character Quotient of Entire Functions

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1` (meromorphic continuation of
`E.LSeries` for every elliptic curve `E` over a number field `K`) to the existence of a
Brauer virtual-character quotient representation `B s * E.LSeries s = A s` on `{s | 3/2 < s.re}`
with entire `A, B : ℂ → ℂ` and Euler-product non-vanishing `B s ≠ 0` on `{s | 3/2 < s.re}`,
split by integrality of `E.j`:

- `H1` (Integral `j`-invariant, `IsIntegral ℤ E.j` — potentially good reduction everywhere,
  including all CM elliptic curves via Deuring's Hecke Grössencharacter theorem): `E.LSeries`
  agrees on `{s | 3/2 < s.re}` with an entire function `A : ℂ → ℂ`.
- `H2` (Non-integral `j`-invariant, `¬IsIntegral ℤ E.j` — potential automorphy and Brauer
  induction): there exist entire functions `A, B : ℂ → ℂ` with `B s ≠ 0` and
  `B s * E.LSeries s = A s` on `{s | 3/2 < s.re}`.

In `main`, we deduce `Meromorphic (fun s ↦ A s / B s)` from `Differentiable ℂ A` and
`Differentiable ℂ B` via `Differentiable.analyticAt` and `MeromorphicAt.div`, and recover
`A s / B s = E.LSeries s` on `{s | 3/2 < s.re}` by cancelling `B s ≠ 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R4

open WeierstrassCurve

/-- Entire analytic continuation of `E.LSeries` for elliptic curves over number fields with
integral `j`-invariant (`IsIntegral ℤ E.j`, including all CM elliptic curves). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    IsIntegral ℤ E.j →
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ ∀ s : ℂ, 3 / 2 < s.re → A s = E.LSeries s

/-- Brauer virtual-character quotient representation `B s * E.LSeries s = A s` with entire
`A, B : ℂ → ℂ` and `B s ≠ 0` on `{s | 3/2 < s.re}` for curves with non-integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬IsIntegral ℤ E.j →
    ∃ A B : ℂ → ℂ, Differentiable ℂ A ∧ Differentiable ℂ B ∧
      ∀ s : ℂ, 3 / 2 < s.re → B s ≠ 0 ∧ B s * E.LSeries s = A s

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases hj : IsIntegral ℤ E.j
  · obtain ⟨A, hA_diff, hA_eq⟩ := h1 K E hj
    refine ⟨A, ?_, hA_eq⟩
    intro z
    exact (hA_diff.analyticAt z).meromorphicAt
  · obtain ⟨A, B, hA_diff, hB_diff, hAB⟩ := h2 K E hj
    refine ⟨fun s ↦ A s / B s, ?_, ?_⟩
    · intro z
      exact (hA_diff.analyticAt z).meromorphicAt.div (hB_diff.analyticAt z).meromorphicAt
    · intro s hs
      obtain ⟨hB_ne, hmul⟩ := hAB s hs
      dsimp only
      rw [← hmul, mul_div_cancel_left₀ _ hB_ne]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R4
