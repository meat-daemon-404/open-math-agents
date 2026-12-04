import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5
import Mathlib

/-!
# Log-Derivative Residue Band at Rank 1 via Simple-Zero Bounds at s = 1

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2` (the frequent half-unit
log-derivative residue band around `1` for rank-1 elliptic curves over number fields) to the
two halves of the rank-1 weak BSD statement at `s = 1`:

- `H1` (Vanishing at `s = 1` for rank `1`): `(1 : WithTop ℤ) ≤ meromorphicOrderAt L 1`.
- `H2` (Non-vanishing of `L'(1)` / simple zero for rank `1`): `meromorphicOrderAt L 1 ≤ (1 : WithTop ℤ)`.

In `main`, `le_antisymm` gives `meromorphicOrderAt L 1 = 1`, so `L z = (z - 1) * g z` on
`𝓝[≠] 1` with `g` analytic and `g 1 ≠ 0`. Hence `(z - 1) * logDeriv L z = 1 + (z - 1) *
(deriv g z / g z) → 1` as `z → 1`, yielding `L (x : ℂ) ≠ 0` and
`|Re((x - 1) * logDeriv L x) - 1| ≤ 1 / 2` eventually (hence frequently) as `x → 1⁺`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R3

open Filter Topology WeierstrassCurve

/-- Vanishing at `s = 1` for rank-1 elliptic curves over number fields:
`meromorphicOrderAt L 1 ≥ 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- Simple-zero upper bound at `s = 1` for rank-1 elliptic curves over number fields:
`meromorphicOrderAt L 1 ≤ 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    meromorphicOrderAt L 1 ≤ (1 : WithTop ℤ)

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5.H2 := by
  intro h1 h2 K _ _ _ E _ L hL hr1
  have hord : meromorphicOrderAt L 1 = ((1 : ℤ) : WithTop ℤ) :=
    le_antisymm (h2 K E L hL hr1) (h1 K E L hL hr1)
  obtain ⟨g, hg_an, hg_ne, hLg⟩ := (meromorphicOrderAt_eq_int_iff (hL.1 1)).1 hord
  have hLg_mul : ∀ᶠ z in 𝓝[≠] (1 : ℂ), L z = (z - 1) * g z := by
    filter_upwards [hLg] with z hz
    simpa [zpow_one, smul_eq_mul] using hz
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hLg_loc : ∀ᶠ z in 𝓝[≠] (1 : ℂ), L =ᶠ[𝓝 z] fun w ↦ (w - 1) * g w := by
    have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), ∀ᶠ w in 𝓝[{(1 : ℂ)}ᶜ] z, L w = (w - 1) * g w :=
      eventually_eventually_nhdsWithin.mpr hLg_mul
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz1
    rwa [hopen.nhdsWithin_eq hz1] at hz
  have hg_diff : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ g z :=
    nhdsWithin_le_nhds (hg_an.eventually_analyticAt.mono fun _ hw ↦ hw.differentiableAt)
  have hg_nz : ∀ᶠ z in 𝓝[≠] (1 : ℂ), g z ≠ 0 :=
    nhdsWithin_le_nhds (hg_an.continuousAt.eventually_ne hg_ne)
  have hL_nz : ∀ᶠ z in 𝓝[≠] (1 : ℂ), L z ≠ 0 := by
    filter_upwards [hLg_mul, hg_nz, self_mem_nhdsWithin] with z hz hgnz hz1
    rw [hz]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) hgnz
  have hlog_eq : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
      (z - 1) * logDeriv L z = (1 : ℂ) + (z - 1) * (deriv g z / g z) := by
    filter_upwards [hLg_mul, hLg_loc, hg_diff, hg_nz, self_mem_nhdsWithin] with z hz hloc hgd hgnz hz1
    have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hlin_hd : HasDerivAt (fun w : ℂ ↦ w - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have hmul_hd : HasDerivAt (fun w : ℂ ↦ (w - 1) * g w) (1 * g z + (z - 1) * deriv g z) z :=
      hlin_hd.mul hgd.hasDerivAt
    have hderiv_L : deriv L z = g z + (z - 1) * deriv g z := by
      rw [hloc.deriv_eq, hmul_hd.deriv, one_mul]
    rw [logDeriv_apply, hderiv_L, hz]
    field_simp [hsub_ne, hgnz]
  have hterm_tendsto :
      Tendsto (fun z : ℂ ↦ (1 : ℂ) + (z - 1) * (deriv g z / g z)) (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) := by
    have hsub_t : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
      have : Tendsto (fun z : ℂ ↦ z - 1) (𝓝 (1 : ℂ)) (𝓝 ((1 : ℂ) - 1)) :=
        (continuousAt_id.sub continuousAt_const).tendsto
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hdg_t : Tendsto (fun z : ℂ ↦ deriv g z / g z) (𝓝[≠] (1 : ℂ)) (𝓝 (deriv g 1 / g 1)) :=
      ((hg_an.deriv.continuousAt.div hg_an.continuousAt hg_ne).tendsto).mono_left nhdsWithin_le_nhds
    have hmul_t : Tendsto (fun z : ℂ ↦ (z - 1) * (deriv g z / g z)) (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa using hsub_t.mul hdg_t
    simpa using tendsto_const_nhds.add hmul_t
  have hlog_tendsto :
      Tendsto (fun z : ℂ ↦ (z - 1) * logDeriv L z) (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) :=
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
      Tendsto (fun x : ℝ ↦ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re») (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hcomp := (Complex.continuous_re.tendsto (1 : ℂ)).comp (hlog_tendsto.comp hofReal)
    simpa [Function.comp_def] using hcomp
  have hband : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» - 1| ≤ 1 / 2 := by
    have hball := (Metric.tendsto_nhds.mp hre_tendsto) (1 / 2) (by norm_num)
    filter_upwards [hball] with x hx
    rw [Real.dist_eq] at hx
    exact le_of_lt hx
  have hnz_real : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), L (x : ℂ) ≠ 0 := hofReal.eventually hL_nz
  apply Filter.Eventually.frequently
  filter_upwards [hnz_real, hband] with x h1x h2x
  exact ⟨h1x, h2x⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R3
