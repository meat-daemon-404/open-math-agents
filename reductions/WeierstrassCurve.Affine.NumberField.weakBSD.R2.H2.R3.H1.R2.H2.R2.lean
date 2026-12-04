import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2
import Mathlib

/-!
# Root-Number Parity via Local Functional-Equation Sign Extraction and Rank Parity Congruence

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R2.H2` (showing that the
root number `w ∈ {1, -1}` in the completed functional equation equals `(-1)^(rank E(K))`)
to the two parity halves of the analytic-algebraic rank congruence:

- `H1` (Even Mordell-Weil rank implies even analytic rank):
  `Even (Module.finrank ℤ E.Point) → meromorphicOrderAt L 1 = m → Even m`.
- `H2` (Odd Mordell-Weil rank implies odd analytic rank):
  `Odd (Module.finrank ℤ E.Point) → meromorphicOrderAt L 1 = m → Odd m`.

In `main`, we prove directly from `meromorphicOrderAt L 1 = m` and the functional equation
`Γ (2 - z) * L (2 - z) = w * (Γ z * L z)` that `(w : ℂ) = (-1 : ℂ) ^ m` by factoring
`L z = (z - 1) ^ m * g z`, cancelling `t ^ m` along `z = 1 + t`, and passing to the limit
`t → 0` with `Γ 1 * g 1 ≠ 0`; then `H1`/`H2` identifies `(-1 : ℂ) ^ m = (-1 : ℂ) ^ rank`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2_H2_R2

open Filter Topology WeierstrassCurve

/-- Even Mordell-Weil rank implies even analytic order of vanishing at `s = 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Even (Module.finrank ℤ E.Point) →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → Even m

/-- Odd Mordell-Weil rank implies odd analytic order of vanishing at `s = 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Odd (Module.finrank ℤ E.Point) →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → Odd m

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _ L hL hne_top Γ w hΓ_an hΓ_ne _ hfe
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
  obtain ⟨g, hg_an, hg_ne, hLg⟩ := (meromorphicOrderAt_eq_int_iff (hL.1 1)).1 hm.symm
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
  have hw_eq : (w : ℂ) = (-1 : ℂ) ^ m :=
    (mul_right_cancel₀ (mul_ne_zero hΓ_ne hg_ne) hlim_eq).symm
  rw [hw_eq]
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with hev | hodd
  · have hm_ev : Even m := h1 K E L hL hev m hm.symm
    have hr_ev : Even (Module.finrank ℤ E.Point : ℤ) := by
      obtain ⟨k, hk⟩ := hev; exact ⟨(k : ℤ), by exact_mod_cast hk⟩
    rw [hm_ev.neg_one_zpow, hr_ev.neg_one_zpow]
  · have hm_odd : Odd m := h2 K E L hL hodd m hm.symm
    have hr_odd : Odd (Module.finrank ℤ E.Point : ℤ) := by
      obtain ⟨k, hk⟩ := hodd; exact ⟨(k : ℤ), by exact_mod_cast hk⟩
    rw [hm_odd.neg_one_zpow, hr_odd.neg_one_zpow]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2_H2_R2
