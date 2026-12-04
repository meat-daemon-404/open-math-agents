import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4
import Mathlib

/-!
# Analytic-Algebraic Rank Parity Congruence via Completed Functional Equation and Root Number Parity

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2` (proving `m % 2 = (rank E(K)) % 2`
whenever `meromorphicOrderAt L 1 = m`) to two classical theorems/conjectures:

- `H1` (Functional equation of the completed Hasse-Weil L-function): for every elliptic curve
  `E / K` and meromorphic continuation `L`, there exist a completion factor `Γ : ℂ → ℂ`
  analytic and non-zero at `1` and a global root number `w ∈ {1, -1}` such that
  `Γ (2 - z) * L (2 - z) = w * (Γ z * L z)` on `𝓝[≠] 1`.
- `H2` (Global Root Number Parity Conjecture): for every such completed functional equation,
  `(w : ℂ) = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)`.

In `main`, factoring `L z = (z - 1) ^ m * g z` near `1` with `g` analytic and `g 1 ≠ 0`,
evaluating the functional equation at `z = 1 + t`, cancelling `t ^ m`, and taking `t → 0`
yields `(w : ℂ) = (-1 : ℂ) ^ m`. Equating this with `H2` gives `(-1 : ℂ) ^ m = (-1 : ℂ) ^ rank`,
from which `m % 2 = (rank : ℤ) % 2` follows immediately.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R4

open Filter Topology WeierstrassCurve

private lemma mod_two_eq_of_neg_one_zpow_eq {a b : ℤ}
    (h : (-1 : ℂ) ^ a = (-1 : ℂ) ^ b) : a % 2 = b % 2 := by
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · rw [Int.even_iff.mp ha, Int.even_iff.mp hb]
  · rw [ha.neg_one_zpow, hb.neg_one_zpow] at h
    norm_num at h
  · rw [ha.neg_one_zpow, hb.neg_one_zpow] at h
    norm_num at h
  · rw [Int.odd_iff.mp ha, Int.odd_iff.mp hb]

/-- Functional equation of the completed Hasse-Weil L-function `Γ(2 - z) L(2 - z) = w Γ(z) L(z)`
near `s = 1` with `Γ` analytic and non-zero at `1` and global root number `w ∈ {1, -1}`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ (Γ : ℂ → ℂ) (w : ℤ),
      AnalyticAt ℂ Γ 1 ∧ Γ 1 ≠ 0 ∧ (w = 1 ∨ w = -1) ∧
      ∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)

/-- Global Root Number Parity Conjecture: the root number `w` in the completed functional
equation equals `(-1) ^ rank(E(K))`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ (Γ : ℂ → ℂ) (w : ℤ),
      AnalyticAt ℂ Γ 1 → Γ 1 ≠ 0 → (w = 1 ∨ w = -1) →
      (∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)) →
      (w : ℂ) = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H2 := by
  intro h1 h2 K _ _ _ E _ L hL m hm
  obtain ⟨Γ, w, hΓ_an, hΓ_ne, hw, hfe⟩ := h1 K E L hL
  have hparity : (w : ℂ) = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) :=
    h2 K E L hL Γ w hΓ_an hΓ_ne hw hfe
  obtain ⟨g, hg_an, hg_ne, hLg⟩ := (meromorphicOrderAt_eq_int_iff (hL.1 1)).1 hm
  have hplus_punc : Tendsto (fun t : ℂ ↦ 1 + t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℂ ↦ 1 + t) (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
        have hc : Continuous (fun t : ℂ ↦ (1 : ℂ) + t) := continuous_const.add continuous_id
        simpa using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
      exact ht
  have hminus_punc : Tendsto (fun t : ℂ ↦ 1 - t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℂ ↦ 1 - t) (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
        have hc : Continuous (fun t : ℂ ↦ (1 : ℂ) - t) := continuous_const.sub continuous_id
        simpa using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_self]
      exact ht
  have hfe_t := hplus_punc.eventually hfe
  have hLg_plus := hplus_punc.eventually hLg
  have hLg_minus := hminus_punc.eventually hLg
  have heq_t : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ),
      (-1 : ℂ) ^ m * (Γ (1 - t) * g (1 - t)) = (w : ℂ) * (Γ (1 + t) * g (1 + t)) := by
    filter_upwards [hfe_t, hLg_plus, hLg_minus, self_mem_nhdsWithin] with t hft hlp hlm ht0
    have h2 : (2 : ℂ) - (1 + t) = 1 - t := by ring
    rw [h2] at hft
    have hlp' : L (1 + t) = t ^ m * g (1 + t) := by
      simpa [add_sub_cancel_left, smul_eq_mul] using hlp
    have hlm' : L (1 - t) = (-t) ^ m * g (1 - t) := by
      simpa [sub_sub_cancel_left, smul_eq_mul] using hlm
    rw [hlp', hlm'] at hft
    have hneg_pow : (-t) ^ m = (-1 : ℂ) ^ m * t ^ m := by
      rw [show -t = (-1 : ℂ) * t by ring, mul_zpow]
    rw [hneg_pow] at hft
    have htm_ne : t ^ m ≠ 0 := zpow_ne_zero m ht0
    apply mul_right_cancel₀ htm_ne
    calc
      (-1 : ℂ) ^ m * (Γ (1 - t) * g (1 - t)) * t ^ m
          = Γ (1 - t) * ((-1 : ℂ) ^ m * t ^ m * g (1 - t)) := by ring
      _ = (w : ℂ) * (Γ (1 + t) * (t ^ m * g (1 + t))) := hft
      _ = (w : ℂ) * (Γ (1 + t) * g (1 + t)) * t ^ m := by ring
  have hplus_nhds : Tendsto (fun t : ℂ ↦ 1 + t) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin hplus_punc
  have hminus_nhds : Tendsto (fun t : ℂ ↦ 1 - t) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin hminus_punc
  have hlhs_t : Tendsto (fun t : ℂ ↦ (-1 : ℂ) ^ m * (Γ (1 - t) * g (1 - t)))
      (𝓝[≠] (0 : ℂ)) (𝓝 ((-1 : ℂ) ^ m * (Γ 1 * g 1))) :=
    tendsto_const_nhds.mul ((hΓ_an.continuousAt.tendsto.comp hminus_nhds).mul
      (hg_an.continuousAt.tendsto.comp hminus_nhds))
  have hrhs_t : Tendsto (fun t : ℂ ↦ (w : ℂ) * (Γ (1 + t) * g (1 + t)))
      (𝓝[≠] (0 : ℂ)) (𝓝 ((w : ℂ) * (Γ 1 * g 1))) :=
    tendsto_const_nhds.mul ((hΓ_an.continuousAt.tendsto.comp hplus_nhds).mul
      (hg_an.continuousAt.tendsto.comp hplus_nhds))
  have hlim_eq : (-1 : ℂ) ^ m * (Γ 1 * g 1) = (w : ℂ) * (Γ 1 * g 1) :=
    tendsto_nhds_unique (hlhs_t.congr' heq_t) hrhs_t
  have hw_eq : (-1 : ℂ) ^ m = (w : ℂ) :=
    mul_right_cancel₀ (mul_ne_zero hΓ_ne hg_ne) hlim_eq
  exact mod_two_eq_of_neg_one_zpow_eq (hw_eq.trans hparity)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R4
