import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3
import Mathlib

/-!
# Fricke Functional Equation of Elliptic Curve q-Series via Modularity and Atkin-Lehner Theory

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H2` (the Fricke transformation law for
the imaginary-axis theta series `∑' n, a_n(E) exp(-2πn t)`) to two classical theorems:

- `H1` (Modularity Theorem for elliptic curves over `ℚ`, Wiles / BCDT): every elliptic curve
  `E / ℚ` has a conductor `N > 0` and an associated weight-2 modular form `f : ℂ → ℂ` for
  `Γ₀(N)` on the upper half-plane `{z | 0 < z.im}` whose Fourier `q`-expansion agrees with
  `E.LFunction`.
- `H2` (Atkin-Lehner Fricke Involution Theorem): every such weight-2 `Γ₀(N)`-modular form
  associated to `E / ℚ` is an eigenform of the Fricke involution `z ↦ -1 / (N * z)` with
  eigenvalue `w ∈ {1, -1}`, i.e. `f (-1 / (N * z)) = w * N * z ^ 2 * f z` on `{z | 0 < z.im}`.

In `main`, we specialize the Fricke relation to the imaginary axis `z = i * t` (`t > 0`),
where `-1 / (N * i * t) = i / (N * t)`, `exp (2π i n (i t)) = exp (-2π n t)`, and
`w * N * (i * t) ^ 2 = (-w) * (N * t ^ 2)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R3

open WeierstrassCurve

private lemma cexp_two_pi_I_mul_I (n : ℕ) (u : ℝ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) * Complex.I)) =
      ((Real.exp (-(2 * Real.pi * (n : ℝ) * u)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  calc
    2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) * Complex.I)
        = (2 * (Real.pi : ℂ) * (n : ℂ) * (u : ℂ)) * (Complex.I * Complex.I) := by ring
    _ = (2 * (Real.pi : ℂ) * (n : ℂ) * (u : ℂ)) * (-1) := by rw [Complex.I_mul_I]
    _ = -(2 * (Real.pi : ℂ) * (n : ℂ) * (u : ℂ)) := by ring

/-- Modularity Theorem (Wiles / BCDT): every elliptic curve `E / ℚ` admits a conductor `N > 0`
and a weight-2 modular form `f` for `Γ₀(N)` on the upper half-plane with `q`-expansion
coefficients `E.LFunction n`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (f : ℂ → ℂ), 0 < N ∧
      (∀ z : ℂ, 0 < z.im →
        f z = ∑' n : ℕ, (E.LFunction n : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z)) ∧
      (∀ (a b c d : ℤ), a * d - b * c = 1 → (N : ℤ) ∣ c →
        ∀ z : ℂ, 0 < z.im →
          f (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))) =
            ((c : ℂ) * z + (d : ℂ)) ^ 2 * f z)

/-- Atkin-Lehner Fricke Involution Theorem: the weight-2 `Γ₀(N)`-modular form associated to
an elliptic curve `E / ℚ` is an eigenform of `W_N : z ↦ -1 / (N * z)` with sign `w ∈ {1, -1}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (f : ℂ → ℂ),
    0 < N →
    (∀ z : ℂ, 0 < z.im →
      f z = ∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z)) →
    (∀ (a b c d : ℤ), a * d - b * c = 1 → (N : ℤ) ∣ c →
      ∀ z : ℂ, 0 < z.im →
        f (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))) =
          ((c : ℂ) * z + (d : ℂ)) ^ 2 * f z) →
    ∃ w : ℤ, (w = 1 ∨ w = -1) ∧
      ∀ z : ℂ, 0 < z.im →
        f ((-1 : ℂ) / ((N : ℂ) * z)) = (w : ℂ) * (N : ℂ) * z ^ 2 * f z

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3.H2 := by
  intro h1 h2 E _
  obtain ⟨N, f, hN, hfour, hmod⟩ := h1 E
  obtain ⟨w, _, hfricke⟩ := h2 E N f hN hfour hmod
  refine ⟨N, -(w : ℂ), hN, fun t ht ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  set z : ℂ := (t : ℂ) * Complex.I
  set z' : ℂ := ((1 / ((N : ℝ) * t) : ℝ) : ℂ) * Complex.I
  have hz_im : 0 < z.im := by
    simp [z, ht]
  have hz'_im : 0 < z'.im := by
    simp [z']
    positivity
  have hinv : (-1 : ℂ) / ((N : ℂ) * z) = z' := by
    simp only [z, z']
    push_cast
    field_simp [hN_ne, ht_ne, Complex.I_ne_zero]
    rw [Complex.I_sq]
  have hf_z : f z = ∑' n : ℕ, (E.LFunction n : ℂ) *
      ((Real.exp (-(2 * Real.pi * (n : ℝ) * t)) : ℝ) : ℂ) := by
    rw [hfour z hz_im]
    refine tsum_congr fun n ↦ ?_
    rw [cexp_two_pi_I_mul_I]
  have hf_z' : f z' = ∑' n : ℕ, (E.LFunction n : ℂ) *
      ((Real.exp (-(2 * Real.pi * (n : ℝ) * (1 / ((N : ℝ) * t)))) : ℝ) : ℂ) := by
    rw [hfour z' hz'_im]
    refine tsum_congr fun n ↦ ?_
    rw [cexp_two_pi_I_mul_I]
  have hfe := hfricke z hz_im
  rw [hinv, hf_z', hf_z] at hfe
  rw [hfe]
  have hz_sq : z ^ 2 = -((t : ℂ) ^ 2) := by
    simp only [z, mul_pow, Complex.I_sq]
    ring
  rw [hz_sq]
  push_cast
  ring

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R3
