import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5
import Mathlib

/-!
# Log-Derivative Residue Band at Rank 0 via Holomorphy and Non-Vanishing at s = 1

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H1` (the frequent half-unit
log-derivative residue band around `0` for rank-0 elliptic curves over number fields) to the
two halves of the rank-0 weak BSD statement at `s = 1`:

- `H1` (Holomorphy at `s = 1` for rank `0`): `(0 : WithTop ℤ) ≤ meromorphicOrderAt L 1`.
- `H2` (Non-vanishing at `s = 1` for rank `0`): `meromorphicOrderAt L 1 ≤ (0 : WithTop ℤ)`.

In `main`, `le_antisymm` gives `meromorphicOrderAt L 1 = 0`, so `L` agrees on `𝓝[≠] 1` with
an analytic function `g` satisfying `g 1 ≠ 0`. Hence `(z - 1) * logDeriv L z = (z - 1) *
(deriv g z / g z) → 0` as `z → 1`, yielding `L (x : ℂ) ≠ 0` and
`|Re((x - 1) * logDeriv L x)| ≤ 1 / 2` eventually (hence frequently) as `x → 1⁺`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H1_R3

open Filter Topology WeierstrassCurve

/-- Holomorphy at `s = 1` for rank-0 elliptic curves over number fields:
`meromorphicOrderAt L 1 ≥ 0`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- Non-vanishing at `s = 1` for rank-0 elliptic curves over number fields:
`meromorphicOrderAt L 1 ≤ 0`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    meromorphicOrderAt L 1 ≤ (0 : WithTop ℤ)

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5.H1 := by
  intro h1 h2 K _ _ _ E _ L hL hr0
  have hord : meromorphicOrderAt L 1 = ((0 : ℤ) : WithTop ℤ) :=
    le_antisymm (h2 K E L hL hr0) (h1 K E L hL hr0)
  obtain ⟨g, hg_an, hg_ne, hLg⟩ := (meromorphicOrderAt_eq_int_iff (hL.1 1)).1 hord
  have hLg_eq : ∀ᶠ z in 𝓝[≠] (1 : ℂ), L z = g z := by
    filter_upwards [hLg] with z hz
    simpa [zpow_zero, one_smul] using hz
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hLg_loc : ∀ᶠ z in 𝓝[≠] (1 : ℂ), L =ᶠ[𝓝 z] g := by
    have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), ∀ᶠ w in 𝓝[{(1 : ℂ)}ᶜ] z, L w = g w :=
      eventually_eventually_nhdsWithin.mpr hLg_eq
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz1
    rwa [hopen.nhdsWithin_eq hz1] at hz
  have hg_nz : ∀ᶠ z in 𝓝[≠] (1 : ℂ), g z ≠ 0 :=
    nhdsWithin_le_nhds (hg_an.continuousAt.eventually_ne hg_ne)
  have hL_nz : ∀ᶠ z in 𝓝[≠] (1 : ℂ), L z ≠ 0 := by
    filter_upwards [hLg_eq, hg_nz] with z hz hgnz
    rwa [hz]
  have hlog_eq : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
      (z - 1) * logDeriv L z = (z - 1) * (deriv g z / g z) := by
    filter_upwards [hLg_eq, hLg_loc] with z hz hloc
    rw [logDeriv_apply, hloc.deriv_eq, hz]
  have hterm_tendsto :
      Tendsto (fun z : ℂ ↦ (z - 1) * (deriv g z / g z)) (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hsub_t : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
      have : Tendsto (fun z : ℂ ↦ z - 1) (𝓝 (1 : ℂ)) (𝓝 ((1 : ℂ) - 1)) :=
        (continuousAt_id.sub continuousAt_const).tendsto
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hdg_t : Tendsto (fun z : ℂ ↦ deriv g z / g z) (𝓝[≠] (1 : ℂ)) (𝓝 (deriv g 1 / g 1)) :=
      ((hg_an.deriv.continuousAt.div hg_an.continuousAt hg_ne).tendsto).mono_left nhdsWithin_le_nhds
    simpa using hsub_t.mul hdg_t
  have hlog_tendsto :
      Tendsto (fun z : ℂ ↦ (z - 1) * logDeriv L z) (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) :=
    hterm_tendsto.congr' (hlog_eq.mono fun _ h ↦ h.symm)
  have hofReal : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 (1 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using Complex.continuous_ofReal.tendsto (1 : ℝ)
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact_mod_cast (ne_of_gt hx)
  have hre_tendsto :
      Tendsto (fun x : ℝ ↦ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re») (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcomp := (Complex.continuous_re.tendsto (0 : ℂ)).comp (hlog_tendsto.comp hofReal)
    simpa [Function.comp_def] using hcomp
  have hband : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re»| ≤ 1 / 2 := by
    have hball := (Metric.tendsto_nhds.mp hre_tendsto) (1 / 2) (by norm_num)
    filter_upwards [hball] with x hx
    rw [Real.dist_eq, sub_zero] at hx
    exact le_of_lt hx
  have hnz_real : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), L (x : ℂ) ≠ 0 := hofReal.eventually hL_nz
  apply Filter.Eventually.frequently
  filter_upwards [hnz_real, hband] with x h1x h2x
  exact ⟨h1x, h2x⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H1_R3
