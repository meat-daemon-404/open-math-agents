import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3
import Mathlib

/-!
# Abscissa of Absolute Convergence < 2 via Hasse Coefficient Growth Bounds

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R3.H1` (showing that
`LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction : ℕ → ℂ) < 2`) to two Hasse-type coefficient
growth bounds separated by the degree of the base number field `K`:

- `H1` (Degree-1 number fields, `Module.finrank ℚ K = 1`): `‖(E.LFunction n : ℂ)‖ ≤ C * n ^ (3/4)`.
- `H2` (Higher-degree number fields, `2 ≤ Module.finrank ℚ K`): `‖(E.LFunction n : ℂ)‖ ≤ C * n ^ (3/4)`.

In `main`, we deduce `LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) ≤ 7 / 4 < 2` via
`LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3_H1_R2

open WeierstrassCurve

/-- Hasse-type coefficient growth bound `‖a_n(E)‖ ≤ C * n^(3/4)` over degree-1 number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 4)

/-- Hasse-type coefficient growth bound `‖a_n(E)‖ ≤ C * n^(3/4)` over number fields of degree
at least `2`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 4)

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3.H1 := by
  intro h1 h2 K _ _ _ E _ _ _ _ _
  have hbound : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    by_cases hdeg1 : Module.finrank ℚ K = 1
    · exact h1 K E hdeg1
    · exact h2 K E (by omega)
  obtain ⟨C, hC⟩ := hbound
  have habs : LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction : ℕ → ℂ) ≤ (((3 : ℝ) / 4 + 1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := (3 : ℝ) / 4)
      ⟨C, fun n hn ↦ hC n (Nat.one_le_iff_ne_zero.mpr hn)⟩
  have hlt : (((3 : ℝ) / 4 + 1 : ℝ) : EReal) < (((2 : ℂ).re : ℝ) : EReal) := by
    exact_mod_cast (by norm_num : (3 : ℝ) / 4 + 1 < 2)
  exact lt_of_le_of_lt habs hlt

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3_H1_R2
