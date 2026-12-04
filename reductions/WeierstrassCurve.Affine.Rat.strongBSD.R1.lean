import FormalConjectures.Millennium.BSD
import Mathlib

/-!
# Strong Birch and Swinnerton-Dyer Conjecture over Q via Four Canonical Pillars

Reduces `WeierstrassCurve.Affine.Rat.strongBSD` (the Clay Millennium strong BSD conjecture
over `ℚ`) to its four canonical mathematical components:

- `H1` (Modularity / Hasse-Weil Meromorphic Continuation over `ℚ`, Wiles / BCDT):
  `E.LSeries` admits a meromorphic continuation `L : ℂ → ℂ` on `ℂ`.
- `H2` (Weak BSD Rank Equality over `ℚ`): `meromorphicOrderAt L 1 = Module.finrank ℤ E.Point`.
- `H3` (Finiteness of Tate-Shafarevich Group `Ш(E/ℚ)`): `Finite E.tateShafarevich`.
- `H4` (Leading-Term Asymptotic BSD Formula over `ℚ`): along `𝓝[≠] 1`,
  `(z - 1) ^ (-rank) * L z → Affine.NumberField.bsdQuotient E`.

In `main`, we extract the local factorization `L z = (z - 1) ^ r • g z` near `1` from
`meromorphicOrderAt_eq_int_iff`, prove `meromorphicTrailingCoeffAt L 1 = g 1`, show
`(z - 1) ^ (-r) * L z → g 1` on `𝓝[≠] 1`, and deduce `meromorphicTrailingCoeffAt L 1 =
Affine.NumberField.bsdQuotient E` by uniqueness of limits.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_strongBSD_R1

open Filter Topology WeierstrassCurve

private lemma meromorphicTrailingCoeffAt_eq_of_tendsto {L : ℂ → ℂ} {r : ℕ} {c : ℂ}
    (hL : MeromorphicAt L 1)
    (hord : meromorphicOrderAt L 1 = ((r : ℤ) : WithTop ℤ))
    (htend : Tendsto (fun z : ℂ ↦ (z - 1) ^ (-(r : ℤ)) * L z) (𝓝[≠] (1 : ℂ)) (𝓝 c)) :
    meromorphicTrailingCoeffAt L 1 = c := by
  obtain ⟨g, hg_an, hg_ne, hLg⟩ := (meromorphicOrderAt_eq_int_iff hL).1 hord
  have htrail : meromorphicTrailingCoeffAt L 1 = g 1 := by
    rw [meromorphicTrailingCoeffAt_congr_nhdsNE hLg]
    have hpow_m : MeromorphicAt ((fun z : ℂ ↦ z - 1) ^ (r : ℤ)) 1 := by fun_prop
    change meromorphicTrailingCoeffAt (((fun z : ℂ ↦ z - 1) ^ (r : ℤ)) • g) 1 = g 1
    rw [hpow_m.meromorphicTrailingCoeffAt_smul hg_an.meromorphicAt,
      (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - 1) 1).meromorphicTrailingCoeffAt_zpow,
      hg_an.meromorphicTrailingCoeffAt_of_ne_zero hg_ne]
    simp [meromorphicTrailingCoeffAt_id_sub_const]
  have hcancel : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), (z - 1) ^ (-(r : ℤ)) * L z = g z := by
    filter_upwards [hLg, self_mem_nhdsWithin] with z hz hz1
    have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [hz, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hsub_ne, neg_add_cancel, zpow_zero, one_mul]
  have hg_tend : Tendsto (fun z : ℂ ↦ (z - 1) ^ (-(r : ℤ)) * L z) (𝓝[≠] (1 : ℂ)) (𝓝 (g 1)) :=
    (hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hcancel.mono fun _ h ↦ h.symm)
  rw [htrail]
  exact tendsto_nhds_unique hg_tend htend

/-- Modularity / Hasse-Weil Meromorphic Continuation over `ℚ` (Wiles / BCDT). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Weak Birch and Swinnerton-Dyer Rank Conjecture over `ℚ`:
the order of vanishing of `L` at `s = 1` equals `Module.finrank ℤ E.Point`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

/-- Finiteness of the Tate-Shafarevich group `Ш(E/ℚ)`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite E.tateShafarevich

/-- Leading-term asymptotic BSD formula over `ℚ` at `s = 1`:
`(z - 1) ^ (-rank) * L z → Affine.NumberField.bsdQuotient E` along `𝓝[≠] 1`. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point →
    Finite E.tateShafarevich →
    Tendsto (fun z : ℂ ↦ (z - 1) ^ (-(Module.finrank ℤ E.Point : ℤ)) * L z)
      (𝓝[≠] (1 : ℂ)) (𝓝 (Affine.NumberField.bsdQuotient E : ℂ))

theorem main : H1 → H2 → H3 → H4 → type_of% @WeierstrassCurve.Affine.Rat.strongBSD := by
  intro h1 h2 h3 h4 E _
  obtain ⟨L, hL⟩ := h1 E
  have hord := h2 E L hL
  have hsha := h3 E
  have htend := h4 E L hL hord hsha
  refine ⟨L, hL, hord, hsha, ?_⟩
  exact meromorphicTrailingCoeffAt_eq_of_tendsto (hL.1 1) (by simpa using hord) htend

end OMA.R_WeierstrassCurve_Affine_Rat_strongBSD_R1
