import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1
import Mathlib

/-!
# Local Growth Bound at s = 1 via Hasse-Weil Holomorphy and Derivative Vanishing

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H2` (the frequent growth bound
`‖t ^ (1 - r) * L (1 + t)‖ ≤ C` along `t = 1 / (n + 1)` where `r = rank E(K)`) to two
canonical hypotheses:

- `H1` (Hasse-Weil holomorphy at `s = 1`): every meromorphic continuation `L` of `E.LSeries`
  agrees on a punctured neighborhood of `1` with a function `g` analytic at `1`.
- `H2` (Weak BSD derivative vanishing): for every such analytic germ `g` at `1`, all
  derivatives `iteratedDeriv k g 1` vanish for `k < Module.finrank ℤ E.Point`.

In `main`, we factor `g z = (z - 1) ^ r * h z` locally near `1` with `h` analytic at `1` by
induction using `dslope`, deduce `t ^ (1 - r) * L (1 + t) = t * h (1 + t) → 0` along
`t = 1 / (n + 1)`, and conclude the boundedness along `atTop`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H2_R2

open Filter Topology WeierstrassCurve

private lemma mul_descFactorial_pred (k i : ℕ) :
    k * (k - 1).descFactorial i = k.descFactorial (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hsub : k - 1 - i = k - (i + 1) := by omega
    rw [hsub]
    calc
      k * ((k - (i + 1)) * (k - 1).descFactorial i)
          = (k - (i + 1)) * (k * (k - 1).descFactorial i) := by ring
      _ = (k - (i + 1)) * k.descFactorial (i + 1) := by rw [ih]

private lemma iteratedDeriv_sub_one_pow (i k : ℕ) (x : ℂ) :
    iteratedDeriv i (fun z : ℂ ↦ (z - 1) ^ k) x =
      (Nat.descFactorial k i : ℂ) * (x - 1) ^ (k - i) := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ']
    have hderiv :
        deriv (fun z : ℂ ↦ (z - 1) ^ k) = fun z : ℂ ↦ (k : ℂ) * (z - 1) ^ (k - 1) := by
      ext z
      have h1 : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ k) ((k : ℂ) * (z - 1) ^ (k - 1) * 1) z :=
        ((hasDerivAt_id z).sub_const 1).pow k
      rw [h1.deriv, mul_one]
    rw [hderiv, iteratedDeriv_const_mul_field, ih (k - 1), ← mul_assoc]
    have hsub : k - 1 - i = k - (i + 1) := by omega
    rw [hsub]
    congr 1
    exact_mod_cast mul_descFactorial_pred k i

private lemma iteratedDeriv_pow_mul_at_center (k : ℕ) (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 1) :
    iteratedDeriv k (fun z : ℂ ↦ (z - 1) ^ k * h z) 1 = (k.factorial : ℂ) * h 1 := by
  have hcont : ContDiffAt ℂ k (fun z : ℂ ↦ (z - 1) ^ k) 1 :=
    ((contDiffAt_id.sub contDiffAt_const).pow k)
  have hh_cd : ContDiffAt ℂ k h 1 := hh.contDiffAt.of_le le_top
  change iteratedDeriv k ((fun z : ℂ ↦ (z - 1) ^ k) * h) 1 = (k.factorial : ℂ) * h 1
  rw [iteratedDeriv_mul hcont hh_cd]
  rw [Finset.sum_eq_single k]
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, iteratedDeriv_zero,
      iteratedDeriv_sub_one_pow, Nat.descFactorial_self, pow_zero, mul_one]
  · intro i hi hne
    have hlt : i < k := Nat.lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hi) hne
    rw [iteratedDeriv_sub_one_pow, sub_self, zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    simp
  · intro hk
    exact absurd (Finset.mem_range_succ_iff.mpr le_rfl) hk

private lemma analyticAt_factor_pow (k : ℕ) :
    ∀ g : ℂ → ℂ, AnalyticAt ℂ g 1 → (∀ j < k, iteratedDeriv j g 1 = 0) →
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧ ∀ᶠ z in 𝓝 (1 : ℂ), g z = (z - 1) ^ k * h z := by
  induction k with
  | zero =>
    intro g hg _
    exact ⟨g, hg, Filter.Eventually.of_forall fun z ↦ by simp⟩
  | succ k ih =>
    intro g hg hvan
    obtain ⟨h, hh, hfg⟩ := ih g hg (fun j hj ↦ hvan j (Nat.lt_succ_of_lt hj))
    have hderiv_eq : iteratedDeriv k g 1 = iteratedDeriv k (fun z ↦ (z - 1) ^ k * h z) 1 :=
      Filter.EventuallyEq.iteratedDeriv_eq k hfg
    have hzero : (k.factorial : ℂ) * h 1 = 0 := by
      rw [← iteratedDeriv_pow_mul_at_center k h hh, ← hderiv_eq]
      exact hvan k (Nat.lt_succ_self k)
    have hh1 : h 1 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    obtain ⟨p, hp⟩ := hh
    refine ⟨dslope h 1, ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩, ?_⟩
    filter_upwards [hfg] with z hz
    rw [hz, pow_succ, mul_assoc]
    congr 1
    have hd : (z - 1) * dslope h 1 z = h z - h 1 := sub_smul_dslope h 1 z
    simpa [hh1] using hd.symm

/-- Hasse-Weil holomorphy at `s = 1`: every meromorphic continuation `L` of `E.LSeries`
agrees near `1` (away from `1`) with an analytic function `g` at `1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ ∀ᶠ z in 𝓝[≠] (1 : ℂ), L z = g z

/-- Weak BSD derivative vanishing: for any analytic germ `g` of `L` at `1`, all derivatives
of order strictly less than `rank(E(K))` vanish at `1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ g : ℂ → ℂ, AnalyticAt ℂ g 1 → (∀ᶠ z in 𝓝[≠] (1 : ℂ), L z = g z) →
      ∀ k < Module.finrank ℤ E.Point, iteratedDeriv k g 1 = 0

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  obtain ⟨g, hg, hLg⟩ := h1 K E L hL
  have hvan := h2 K E L hL g hg hLg
  set r : ℕ := Module.finrank ℤ E.Point
  obtain ⟨h, hh, hgh⟩ := analyticAt_factor_pow r g hg hvan
  have ht_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1)) atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
    rw [Complex.ofReal_zero] at hcomp
    refine hcomp.congr fun n ↦ ?_
    simp
  have ht_ne : ∀ n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ≠ 0 := by
    intro n
    apply div_ne_zero one_ne_zero
    exact_mod_cast (Nat.succ_ne_zero n)
  have h1t_tendsto_punc :
      Tendsto (fun n : ℕ ↦ (1 : ℂ) + 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · simpa using tendsto_const_nhds.add ht_tendsto
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
      exact ht_ne n
  have h1t_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℂ) + 1 / ((n : ℂ) + 1)) atTop (𝓝 (1 : ℂ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin h1t_tendsto_punc
  have hLg_ev : ∀ᶠ n : ℕ in atTop, L (1 + 1 / ((n : ℂ) + 1)) = g (1 + 1 / ((n : ℂ) + 1)) :=
    h1t_tendsto_punc.eventually hLg
  have hgh_ev : ∀ᶠ n : ℕ in atTop,
      g (1 + 1 / ((n : ℂ) + 1)) = (1 / ((n : ℂ) + 1)) ^ r * h (1 + 1 / ((n : ℂ) + 1)) := by
    filter_upwards [h1t_tendsto.eventually hgh] with n hn
    simpa [add_sub_cancel_left] using hn
  have hprod_tendsto :
      Tendsto (fun n : ℕ ↦ (1 / ((n : ℂ) + 1)) * h (1 + 1 / ((n : ℂ) + 1))) atTop (𝓝 (0 : ℂ)) := by
    have hh_tendsto : Tendsto (fun n : ℕ ↦ h (1 + 1 / ((n : ℂ) + 1))) atTop (𝓝 (h 1)) :=
      hh.continuousAt.tendsto.comp h1t_tendsto
    simpa using ht_tendsto.mul hh_tendsto
  have hnorm_ev : ∀ᶠ n : ℕ in atTop,
      ‖(1 / ((n : ℂ) + 1)) * h (1 + 1 / ((n : ℂ) + 1))‖ ≤ (1 : ℝ) := by
    have hball := (Metric.tendsto_nhds.mp hprod_tendsto) 1 zero_lt_one
    filter_upwards [hball] with n hn
    rw [dist_zero_right] at hn
    exact le_of_lt hn
  refine ⟨1, ?_⟩
  apply Filter.Eventually.frequently
  filter_upwards [hLg_ev, hgh_ev, hnorm_ev] with n hLn hgn hbn
  dsimp only
  rw [hLn, hgn, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (ht_ne n)]
  have hexp : (1 - (r : ℤ)) + (r : ℤ) = 1 := by ring
  rw [hexp, zpow_one]
  exact hbn

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H2_R2
