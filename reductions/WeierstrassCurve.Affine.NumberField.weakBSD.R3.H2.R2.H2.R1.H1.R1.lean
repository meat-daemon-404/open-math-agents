import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1
import Mathlib

/-!
# Mordell-Weil Theorem via Weak Mordell-Weil and Infinite Descent on Canonical Heights

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R1.H1` (finite generation
`Module.Finite ℤ E.Point` of the Mordell-Weil group of an elliptic curve over a number field)
to the two classical pillars of the Mordell-Weil proof (Silverman, Chapter VIII):

- `H1` (Weak Mordell-Weil Theorem): the quotient `E(K) / 2 E(K)` is finite.
- `H2` (Existence of a descent height function with the Northcott property): there exists
  `h : E.Point → ℝ` with finite sublevel sets `{P | h P ≤ B}`, translation bound
  `h (P + Q) ≤ 2 * h P + C(Q)`, and duplication lower bound `4 * h P - C₂ ≤ h (2 • P)`.

In `main`, we formalize the full Mordell-Weil Descent Theorem (Silverman Ch. VIII, Thm. 3.1):
picking finite coset representatives `Q₁, ..., Q_m` of `E(K) / 2 E(K)` and all points in the
finite Northcott ball `S = {P | h P ≤ max 0 (C₁ + C₂) + 1}`, any hypothetical point outside
the finitely generated subgroup `G = span ℤ (S ∪ {Qᵢ})` yields a height-minimal counterexample
`P₀` inside the finite sublevel set `{P | h P ≤ h P₀}`, whose descent `R` with
`P₀ = Qᵢ + 2 • R` lies outside `G` yet satisfies `h R < h P₀`, contradiction.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H1_R1

open WeierstrassCurve

/-- Weak Mordell-Weil Theorem: for every elliptic curve `E / K` over a number field,
the quotient `E(K) / 2 E(K)` is finite (equivalently, `E(K)` is covered by finitely many
cosets of `2 • E(K)`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ reps : Finset E.Point, ∀ P : E.Point, ∃ Q ∈ reps, ∃ R : E.Point, P = Q + 2 • R

/-- Existence of a Weil / Néron-Tate descent height on `E(K)` satisfying the Northcott
finiteness property, the translation upper bound, and the duplication lower bound. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ h : E.Point → ℝ,
      (∀ B : ℝ, {P : E.Point | h P ≤ B}.Finite) ∧
      (∀ Q : E.Point, ∃ C : ℝ, ∀ P : E.Point, h (P + Q) ≤ 2 * h P + C) ∧
      (∃ C₂ : ℝ, ∀ P : E.Point, 4 * h P - C₂ ≤ h (2 • P))

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨reps, hreps⟩ := h1 K E
  obtain ⟨h, hnorth, htrans, C₂, hdup⟩ := h2 K E
  choose Ctrans hCtrans using fun Q : E.Point ↦ htrans (-Q)
  let C₁ : ℝ := reps.sup' (by
    obtain ⟨Q, hQ, _⟩ := hreps 0
    exact ⟨Q, hQ⟩) (fun Q ↦ Ctrans Q)
  have hC₁ : ∀ Q ∈ reps, ∀ P : E.Point, h (P - Q) ≤ 2 * h P + C₁ := by
    intro Q hQ P
    have hle : Ctrans Q ≤ C₁ := Finset.le_sup' (f := fun q ↦ Ctrans q) hQ
    have h1 := hCtrans Q P
    rw [sub_eq_add_neg]
    linarith
  let B : ℝ := max 0 (C₁ + C₂) + 1
  have hS_fin : {P : E.Point | h P ≤ B}.Finite := hnorth B
  let genSet : Finset E.Point := hS_fin.toFinset ∪ reps
  let G : Submodule ℤ E.Point := Submodule.span ℤ (genSet : Set E.Point)
  have hG_top : G = ⊤ := by
    rw [eq_top_iff]
    intro P _
    by_contra hP
    let T_set : Set E.Point := {X : E.Point | h X ≤ h P ∧ X ∉ G}
    have hT_fin : T_set.Finite := (hnorth (h P)).subset fun X hX ↦ hX.1
    let T : Finset E.Point := hT_fin.toFinset
    have hT_nonempty : T.Nonempty := ⟨P, hT_fin.mem_toFinset.mpr ⟨le_rfl, hP⟩⟩
    obtain ⟨P₀, hP₀_mem, hP₀_min⟩ := T.exists_min_image h hT_nonempty
    have hP₀_spec : h P₀ ≤ h P ∧ P₀ ∉ G := hT_fin.mem_toFinset.mp hP₀_mem
    have hP₀_gt : B < h P₀ := by
      by_contra hle
      have hmem : P₀ ∈ genSet := Finset.mem_union_left reps (hS_fin.mem_toFinset.mpr (le_of_not_gt hle))
      exact hP₀_spec.2 (Submodule.subset_span hmem)
    obtain ⟨Q, hQ_mem, R, hP₀_eq⟩ := hreps P₀
    have hQ_G : Q ∈ G := Submodule.subset_span (Finset.mem_union_right _ hQ_mem)
    have hR_not_G : R ∉ G := by
      intro hR_G
      have h2R_G : 2 • R ∈ G := G.smul_mem (2 : ℤ) hR_G
      have : Q + 2 • R ∈ G := G.add_mem hQ_G h2R_G
      rw [← hP₀_eq] at this
      exact hP₀_spec.2 this
    have h2R_eq : 2 • R = P₀ - Q := by
      rw [hP₀_eq, add_sub_cancel_left]
    have hdupR : 4 * h R - C₂ ≤ h (2 • R) := hdup R
    have htransP₀ : h (P₀ - Q) ≤ 2 * h P₀ + C₁ := hC₁ Q hQ_mem P₀
    rw [h2R_eq] at hdupR
    have hR_lt : h R < h P₀ := by
      have hB1 : 0 < h P₀ := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ max 0 (C₁ + C₂) + 1) hP₀_gt
      have hB2 : C₁ + C₂ < h P₀ := lt_of_le_of_lt (by linarith [le_max_right 0 (C₁ + C₂)]) hP₀_gt
      linarith
    have hR_T : R ∈ T := hT_fin.mem_toFinset.mpr ⟨le_trans (le_of_lt hR_lt) hP₀_spec.1, hR_not_G⟩
    exact not_lt_of_ge (hP₀_min R hR_T) hR_lt
  rw [Module.finite_def, ← hG_top]
  exact Submodule.fg_span genSet.finite_toSet

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H1_R1
