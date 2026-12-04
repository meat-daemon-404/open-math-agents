import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1
import Mathlib

/-!
# Analytic Rank vs p-Selmer Corank Split into Analytic Rank 1 and Higher Rank

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H2` (bounding positive
analytic rank `n > 0` by `Module.finrank ℤ E.Point + Nat.log p (Nat.card (Ш[p]_div))`) to
the two distinct regimes:

- `H1` (Analytic rank `1` — Gross-Zagier / Kolyvagin / Yuan-Zhang-Zhang Selmer bound):
  `meromorphicOrderAt L 1 = 1 → 1 ≤ rank(E(K)) + log_p |Ш[p]_div|`.
- `H2` (Higher analytic rank `2 ≤ n` — open higher-rank `p`-Selmer corank bound):
  `2 ≤ n → meromorphicOrderAt L 1 = n → n ≤ rank(E(K)) + log_p |Ш[p]_div|`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R3

open WeierstrassCurve

/-- Analytic rank `1` is bounded by `rank(E(K)) + corank_p(Ш(E/K))` (Gross-Zagier /
Kolyvagin / Yuan-Zhang-Zhang regime). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → ∀ (p : ℕ), p.Prime →
    meromorphicOrderAt L 1 = ((1 : ℕ) : WithTop ℤ) →
    1 ≤ Module.finrank ℤ E.Point + Nat.log p
      (Nat.card {x : E.tateShafarevich // p • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (p ^ j : ℕ) • y = x})

/-- Higher analytic rank `2 ≤ n` is bounded by `rank(E(K)) + corank_p(Ш(E/K))`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → ∀ (p : ℕ), p.Prime →
    ∀ n : ℕ, 2 ≤ n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
    n ≤ Module.finrank ℤ E.Point + Nat.log p
      (Nat.card {x : E.tateShafarevich // p • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (p ^ j : ℕ) • y = x})

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL p hp n hn hord
  by_cases hn1 : n = 1
  · subst hn1
    exact h1 K E L hL p hp hord
  · exact h2 K E L hL p hp n (by omega) hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R3
