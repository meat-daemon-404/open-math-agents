import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1
import Mathlib

/-!
# Triviality of p-Divisible Tate-Shafarevich Subgroup via Finiteness of Ш(E/K)[p^∞]

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H1` (existence of a prime
`p` such that `Ш(E/K)[p]` contains no non-zero infinitely `p`-divisible element) to the
finiteness of the `p`-primary subgroup `Ш(E/K)[p^∞]`, split by integrality of `E.j`:

- `H1` (Finiteness of `Ш(E/K)[p^∞]` for curves with integral `j`-invariant, `IsIntegral ℤ E.j`).
- `H2` (Finiteness of `Ш(E/K)[p^∞]` for curves with non-integral `j`-invariant, `¬IsIntegral ℤ E.j`).

In `main`, given finiteness of `P := {z : E.tateShafarevich // ∃ k : ℕ, (p ^ k : ℕ) • z = 0}`,
taking the maximum exponent `M` over all elements of the finite type `P` yields `(p ^ M) • z = 0`
for every `z ∈ P`. If `p • x = 0` and `(p ^ M) • y = x`, then `(p ^ (M + 1)) • y = p • x = 0`,
so `y ∈ P` and hence `x = (p ^ M) • y = 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H1_R3

open WeierstrassCurve

/-- Finiteness of some `p`-primary subgroup `Ш(E/K)[p^∞]` for elliptic curves over number
fields with integral `j`-invariant (`IsIntegral ℤ E.j`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    IsIntegral ℤ E.j →
    ∃ p : ℕ, p.Prime ∧ Finite {z : E.tateShafarevich // ∃ k : ℕ, (p ^ k : ℕ) • z = 0}

/-- Finiteness of some `p`-primary subgroup `Ш(E/K)[p^∞]` for elliptic curves over number
fields with non-integral `j`-invariant (`¬IsIntegral ℤ E.j`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬IsIntegral ℤ E.j →
    ∃ p : ℕ, p.Prime ∧ Finite {z : E.tateShafarevich // ∃ k : ℕ, (p ^ k : ℕ) • z = 0}

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  have hfin_ex : ∃ p : ℕ, p.Prime ∧ Finite {z : E.tateShafarevich // ∃ k : ℕ, (p ^ k : ℕ) • z = 0} := by
    by_cases hj : IsIntegral ℤ E.j
    · exact h1 K E hj
    · exact h2 K E hj
  obtain ⟨p, hp, hfin⟩ := hfin_ex
  refine ⟨p, hp, ?_⟩
  let P := {z : E.tateShafarevich // ∃ k : ℕ, (p ^ k : ℕ) • z = 0}
  haveI : Fintype P := Fintype.ofFinite P
  choose exp hexp using fun z : P ↦ z.2
  let M : ℕ := Finset.univ.sup exp
  have hkill : ∀ z : P, (p ^ M : ℕ) • z.1 = 0 := by
    intro z
    have hle : exp z ≤ M := Finset.le_sup (f := exp) (Finset.mem_univ z)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, mul_comm, mul_smul, hexp z, smul_zero]
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have ha0 : a.1 = 0 := by
    obtain ⟨y, hy⟩ := a.2.2 M
    have hyP : ∃ k : ℕ, (p ^ k : ℕ) • y = 0 := by
      refine ⟨M + 1, ?_⟩
      rw [pow_succ', mul_smul, hy, a.2.1]
    have h0 := hkill ⟨y, hyP⟩
    rw [← hy, h0]
  have hb0 : b.1 = 0 := by
    obtain ⟨y, hy⟩ := b.2.2 M
    have hyP : ∃ k : ℕ, (p ^ k : ℕ) • y = 0 := by
      refine ⟨M + 1, ?_⟩
      rw [pow_succ', mul_smul, hy, b.2.1]
    have h0 := hkill ⟨y, hyP⟩
    rw [← hy, h0]
  rw [ha0, hb0]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H1_R3
