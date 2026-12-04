import FormalConjectures.Millennium.NavierStokes

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2 of Existence And Smoothness Of The Navier-Stokes Equation - navier stokes existence and smoothness periodic
-- Credit: @meat-daemon-404
-- Beale-Kato-Majda vorticity blowup dichotomy combined with Galilean zero-mean and viscosity rescaling symmetry on the 3-torus.

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry NavierStokes
open scoped Laplacian

/-- The unit 3-cube `[0, 1]^3` in `ℝ³`. -/
def unitCube : Set ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)

/-- The spatial average of a vector field over the unit 3-cube `[0, 1]^3`. -/
noncomputable def spatialMean (u : ℝ³ → ℝ³) : ℝ³ :=
  ∫ x in unitCube, u x

/-- The 3D vorticity (curl) `∇ × u` computed from the spatial Jacobian `fderiv ℝ u x`. -/
noncomputable def curl3 (u : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
    (fderiv ℝ u x (EuclideanSpace.single 1 1)).ofLp 2 -
      (fderiv ℝ u x (EuclideanSpace.single 2 1)).ofLp 1,
    (fderiv ℝ u x (EuclideanSpace.single 2 1)).ofLp 0 -
      (fderiv ℝ u x (EuclideanSpace.single 0 1)).ofLp 2,
    (fderiv ℝ u x (EuclideanSpace.single 0 1)).ofLp 1 -
      (fderiv ℝ u x (EuclideanSpace.single 1 1)).ofLp 0]

/-- A local smooth 1-periodic solution to unit-viscosity unforced Navier-Stokes on `[0, T)`. -/
def LocalPeriodicSolution (w₀ : ℝ³ → ℝ³) (T : ℝ)
    (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ) : Prop :=
  (∀ x, ∀ t ∈ Ico 0 T,
    derivWithin (w x ·) (Ici 0) t + fderiv ℝ (w · t) x (w x t) =
      Δ (w · t) x - gradient (q · t) x) ∧
  (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (w · t) x = 0) ∧
  (∀ x, w x 0 = w₀ x) ∧
  ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T) ∧
  ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico 0 T) ∧
  (∀ t ∈ Ico 0 T, IsOnePeriodic (w · t)) ∧
  (∀ t ∈ Ico 0 T, IsOnePeriodic (q · t))

private lemma volume_unitCube : volume unitCube = 1 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hpre : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) = unitCube := by
    ext x
    simp only [unitCube, Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx
      exact ⟨x.ofLp, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [← hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  simp

private lemma isCompact_unitCube : IsCompact unitCube := by
  have hc : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact hc.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

private lemma spatialMean_sub_self {u : ℝ³ → ℝ³} (hu : Continuous u) :
    spatialMean (fun x => u x - spatialMean u) = 0 := by
  have hint : IntegrableOn u unitCube volume :=
    hu.continuousOn.integrableOn_compact isCompact_unitCube
  have hconst : IntegrableOn (fun _ : ℝ³ => spatialMean u) unitCube volume :=
    integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  change ∫ x in unitCube, (u x - spatialMean u) = 0
  rw [integral_sub hint hconst, setIntegral_const, Measure.real, volume_unitCube]
  simp [spatialMean]

private lemma norm_le_sum_abs_fin3 (v : ℝ³) :
    ‖v‖ ≤ |v.ofLp 0| + |v.ofLp 1| + |v.ofLp 2| := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (v.ofLp 0), abs_nonneg (v.ofLp 1), abs_nonneg (v.ofLp 2),
    sq_abs (v.ofLp 0), sq_abs (v.ofLp 1), sq_abs (v.ofLp 2)]

private lemma norm_curl3_le (u : ℝ³ → ℝ³) (x : ℝ³) :
    ‖curl3 u x‖ ≤ 6 * ‖fderiv ℝ u x‖ := by
  have hcomp : ∀ i j : Fin 3,
      |(fderiv ℝ u x (EuclideanSpace.single i 1)).ofLp j| ≤ ‖fderiv ℝ u x‖ := by
    intro i j
    have h1 : |(fderiv ℝ u x (EuclideanSpace.single i 1)).ofLp j| ≤
        ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ u x (EuclideanSpace.single i 1)) j
    have h2 : ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ≤
        ‖fderiv ℝ u x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : ℝ³)‖ :=
      (fderiv ℝ u x).le_opNorm _
    have h3 : ‖(EuclideanSpace.single i (1 : ℝ) : ℝ³)‖ = 1 := by
      simp
    rw [h3, mul_one] at h2
    linarith
  have hsum := norm_le_sum_abs_fin3 (curl3 u x)
  have h0 : |(curl3 u x).ofLp 0| ≤ 2 * ‖fderiv ℝ u x‖ := by
    change |(fderiv ℝ u x (EuclideanSpace.single 1 1)).ofLp 2 -
      (fderiv ℝ u x (EuclideanSpace.single 2 1)).ofLp 1| ≤ 2 * ‖fderiv ℝ u x‖
    linarith [abs_sub ((fderiv ℝ u x (EuclideanSpace.single 1 1)).ofLp 2)
      ((fderiv ℝ u x (EuclideanSpace.single 2 1)).ofLp 1), hcomp 1 2, hcomp 2 1]
  have h1 : |(curl3 u x).ofLp 1| ≤ 2 * ‖fderiv ℝ u x‖ := by
    change |(fderiv ℝ u x (EuclideanSpace.single 2 1)).ofLp 0 -
      (fderiv ℝ u x (EuclideanSpace.single 0 1)).ofLp 2| ≤ 2 * ‖fderiv ℝ u x‖
    linarith [abs_sub ((fderiv ℝ u x (EuclideanSpace.single 2 1)).ofLp 0)
      ((fderiv ℝ u x (EuclideanSpace.single 0 1)).ofLp 2), hcomp 2 0, hcomp 0 2]
  have h2 : |(curl3 u x).ofLp 2| ≤ 2 * ‖fderiv ℝ u x‖ := by
    change |(fderiv ℝ u x (EuclideanSpace.single 0 1)).ofLp 1 -
      (fderiv ℝ u x (EuclideanSpace.single 1 1)).ofLp 0| ≤ 2 * ‖fderiv ℝ u x‖
    linarith [abs_sub ((fderiv ℝ u x (EuclideanSpace.single 0 1)).ofLp 1)
      ((fderiv ℝ u x (EuclideanSpace.single 1 1)).ofLp 0), hcomp 0 1, hcomp 1 0]
  linarith

private lemma initialPeriodic_rescale_shift {nu : ℝ} {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionPeriodic u₀) (c : ℝ³) :
    InitialVelocityConditionPeriodic (fun x => (1 / nu) • u₀ x - c) where
  div_free x := by
    have hd : DifferentiableAt ℝ u₀ x := hu₀.smooth.differentiable (by simp) x
    have h1 : DifferentiableAt ℝ (fun y => (1 / nu) • u₀ y) x := hd.const_smul (1 / nu)
    have h2 : DifferentiableAt ℝ (fun _ : ℝ³ => -c) x := differentiableAt_const _
    have heq : (fun y => (1 / nu) • u₀ y - c) = (fun y => (1 / nu) • u₀ y + (-c)) := by
      ext y; abel
    rw [heq, divergence_add h1 h2, divergence_smul (1 / nu) hd, divergence_const, hu₀.div_free x]
    ring
  smooth := (hu₀.smooth.const_smul (1 / nu)).sub contDiff_const
  isOnePeriodic x i := by
    simp [hu₀.isOnePeriodic x i]

private lemma fderiv_comp_sub_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ³ → F} {a x : ℝ³} (hg : DifferentiableAt ℝ g (x - a)) :
    fderiv ℝ (fun y => g (y - a)) x = fderiv ℝ g (x - a) := by
  have h1 : HasFDerivAt (fun y : ℝ³ => y - a) (ContinuousLinearMap.id ℝ ℝ³) x :=
    (hasFDerivAt_id x).sub_const a
  have h2 : HasFDerivAt g (fderiv ℝ g (x - a)) (x - a) := hg.hasFDerivAt
  have h3 : HasFDerivAt (fun y => g (y - a)) ((fderiv ℝ g (x - a)).comp (ContinuousLinearMap.id ℝ ℝ³)) x :=
    h2.comp x h1
  simpa using h3.fderiv

private lemma laplacian_comp_sub_const {g : ℝ³ → ℝ³} {a x : ℝ³} :
    Δ (fun y => g (y - a)) x = Δ g (x - a) := by
  have heq : (fun y => g (y - a)) = (fun y => g (y + (-a))) := by
    ext y; simp [sub_eq_add_neg]
  rw [heq]
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_comp_add_right]
  simp [sub_eq_add_neg]

private lemma galilean_rescale_periodic {nu : ℝ} (hnu : nu > 0) {u₀ : ℝ³ → ℝ³} (c : ℝ³)
    {w : ℝ³ → ℝ → ℝ³} {q : ℝ³ → ℝ → ℝ}
    (hw : NavierStokesExistenceAndSmoothnessPeriodic 1 (fun x => (1 / nu) • u₀ x - c) 0 w q) :
    NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0
      (fun x t => nu • w (x - (nu * t) • c) (nu * t) + nu • c)
      (fun x t => nu ^ 2 * q (x - (nu * t) • c) (nu * t)) := by
  set v : ℝ³ → ℝ → ℝ³ := fun x t => nu • w (x - (nu * t) • c) (nu * t) + nu • c
  set p : ℝ³ → ℝ → ℝ := fun x t => nu ^ 2 * q (x - (nu * t) • c) (nu * t)
  have hphi_smooth : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1 - (nu * z.2) • c, nu * z.2)) :=
    (contDiff_fst.sub ((contDiff_const.mul contDiff_snd).smul contDiff_const)).prodMk
      (contDiff_const.mul contDiff_snd)
  have hphi_maps : MapsTo (fun z : ℝ³ × ℝ => (z.1 - (nu * z.2) • c, nu * z.2))
      (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    exact ⟨Set.mem_univ _, mul_nonneg hnu.le ht⟩
  have hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0) := by
    have hcomp : ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ => (↿w) (z.1 - (nu * z.2) • c, nu * z.2))
        (univ ×ˢ Ici 0) :=
      hw.velocity_smooth.comp hphi_smooth.contDiffOn hphi_maps
    exact (hcomp.const_smul nu).add contDiffOn_const
  have hp_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ici 0) := by
    have hcomp : ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ => (↿q) (z.1 - (nu * z.2) • c, nu * z.2))
        (univ ×ˢ Ici 0) :=
      hw.pressure_smooth.comp hphi_smooth.contDiffOn hphi_maps
    exact contDiffOn_const.mul hcomp
  have hw_space_smooth : ∀ s ≥ 0, ContDiff ℝ ∞ (w · s) := fun s hs => by
    have h1 : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿w) (x, s)) univ :=
      hw.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨Set.mem_univ _, hs⟩)
    exact contDiffOn_univ.mp h1
  have hq_space_smooth : ∀ s ≥ 0, ContDiff ℝ ∞ (q · s) := fun s hs => by
    have h1 : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿q) (x, s)) univ :=
      hw.pressure_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨Set.mem_univ _, hs⟩)
    exact contDiffOn_univ.mp h1
  have hderiv_v : ∀ x, ∀ t ≥ 0,
      fderiv ℝ (v · t) x = nu • fderiv ℝ (w · (nu * t)) (x - (nu * t) • c) := by
    intro x t ht
    have hwt : DifferentiableAt ℝ (w · (nu * t)) (x - (nu * t) • c) :=
      (hw_space_smooth (nu * t) (mul_nonneg hnu.le ht)).differentiable (by simp) _
    have hsub : DifferentiableAt ℝ (fun y => w (y - (nu * t) • c) (nu * t)) x :=
      hwt.comp x ((differentiableAt_id).sub (differentiableAt_const _))
    have hadd : fderiv ℝ (v · t) x =
        fderiv ℝ (fun y => nu • w (y - (nu * t) • c) (nu * t)) x :=
      fderiv_add_const (nu • c)
    rw [hadd, fderiv_fun_const_smul hsub nu, fderiv_comp_sub_const hwt]
  refine
    { navier_stokes := fun x t ht => ?_
      div_free := fun x t ht => ?_
      initial_condition := fun x => ?_
      velocity_smooth := hv_smooth
      pressure_smooth := hp_smooth
      isOnePeriodic_velocity := fun t ht x i => ?_
      isOnePeriodic_pressure := fun t ht x i => ?_ }
  · -- PDE verification with Galilean cancellation and viscosity scaling
    set s : ℝ := nu * t
    have hs : s ≥ 0 := mul_nonneg hnu.le ht
    set y : ℝ³ := x - s • c
    have hw_diff : DifferentiableWithinAt ℝ (↿w) (univ ×ˢ Ici 0) (y, s) :=
      (hw.velocity_smooth (y, s) ⟨Set.mem_univ _, hs⟩).differentiableWithinAt (by simp)
    have hL_eval : ∀ z : ℝ³ × ℝ,
        fderivWithin ℝ (↿w) (univ ×ˢ Ici 0) (y, s) z =
          fderiv ℝ (w · s) y z.1 + z.2 • derivWithin (w y ·) (Ici 0) s := by
      intro z
      set L := fderivWithin ℝ (↿w) (univ ×ˢ Ici 0) (y, s)
      have hL : HasFDerivWithinAt (↿w) L (univ ×ˢ Ici 0) (y, s) :=
        hw_diff.hasFDerivWithinAt
      have h1 : HasFDerivAt (fun x' : ℝ³ => (↿w) (x', s))
          (L.comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) y := by
        have hinl : HasFDerivWithinAt (fun x' : ℝ³ => (x', s))
            (ContinuousLinearMap.inl ℝ ℝ³ ℝ) univ y :=
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)).hasFDerivWithinAt
        have hcomp := hL.comp y hinl (fun x' _ => Set.mk_mem_prod (Set.mem_univ _) hs)
        exact (hasFDerivWithinAt_univ.mp hcomp)
      have h2 : HasDerivWithinAt (w y ·) (L (0, 1)) (Ici 0) s := by
        have hinr : HasDerivWithinAt (fun t' : ℝ => (y, t')) (0, (1 : ℝ)) (Ici 0) s :=
          (hasDerivWithinAt_const s (Ici 0) y).prodMk (hasDerivWithinAt_id s (Ici 0))
        have hmaps : MapsTo (fun t' : ℝ => (y, t')) (Ici 0) (univ ×ˢ Ici 0) :=
          fun t' ht' => Set.mk_mem_prod (Set.mem_univ _) ht'
        exact hL.comp_hasDerivWithinAt s hinr hmaps
      have hfx : fderiv ℝ (w · s) y = L.comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ) := h1.fderiv
      have hdt : derivWithin (w y ·) (Ici 0) s = L (0, 1) :=
        h2.derivWithin (uniqueDiffOn_Ici 0 s hs)
      have hz : z = (z.1, 0) + z.2 • ((0 : ℝ³), (1 : ℝ)) := by
        ext <;> simp
      calc
        L z = L ((z.1, 0) + z.2 • ((0 : ℝ³), (1 : ℝ))) := by rw [← hz]
        _ = L (z.1, 0) + z.2 • L (0, 1) := by rw [map_add, map_smul]
        _ = fderiv ℝ (w · s) y z.1 + z.2 • derivWithin (w y ·) (Ici 0) s := by
          rw [hfx, hdt]; rfl
    have hcurve : HasDerivWithinAt (fun t' : ℝ => (x - (nu * t') • c, nu * t'))
        (-(nu • c), nu) (Ici 0) t := by
      have hmul : HasDerivWithinAt (fun t' : ℝ => nu * t') nu (Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul nu
      have hsm : HasDerivWithinAt (fun t' : ℝ => (nu * t') • c) (nu • c) (Ici 0) t :=
        hmul.smul_const c
      simpa using ((hasDerivWithinAt_const t (Ici 0) x).sub hsm).prodMk hmul
    have hcomp_t : HasDerivWithinAt (fun t' : ℝ => w (x - (nu * t') • c) (nu * t'))
        (fderivWithin ℝ (↿w) (univ ×ˢ Ici 0) (y, s) (-(nu • c), nu)) (Ici 0) t := by
      have hmaps : MapsTo (fun t' : ℝ => (x - (nu * t') • c, nu * t')) (Ici 0) (univ ×ˢ Ici 0) :=
        fun t' ht' => ⟨Set.mem_univ _, mul_nonneg hnu.le ht'⟩
      exact hw_diff.hasFDerivWithinAt.comp_hasDerivWithinAt t hcurve hmaps
    have hv_t : HasDerivWithinAt (v x ·)
        (nu • fderivWithin ℝ (↿w) (univ ×ˢ Ici 0) (y, s) (-(nu • c), nu)) (Ici 0) t :=
      (hcomp_t.const_smul nu).add_const (nu • c)
    have hdt_v : derivWithin (v x ·) (Ici 0) t =
        nu ^ 2 • derivWithin (w y ·) (Ici 0) s - nu ^ 2 • fderiv ℝ (w · s) y c := by
      rw [hv_t.derivWithin (uniqueDiffOn_Ici 0 t ht), hL_eval (-(nu • c), nu)]
      simp only [map_neg, map_smul, smul_add, smul_neg, smul_smul]
      rw [sq]
      abel
    have hconv_v : fderiv ℝ (v · t) x (v x t) =
        nu ^ 2 • fderiv ℝ (w · s) y (w y s) + nu ^ 2 • fderiv ℝ (w · s) y c := by
      rw [hderiv_v x t ht]
      simp only [v, FunLike.coe_smul, Pi.smul_apply, map_add, map_smul, smul_smul, sq]
      rfl
    have hlap_v : Δ (v · t) x = nu • Δ (w · s) y := by
      have hws : ContDiffAt ℝ 2 (fun z => w (z - s • c) s) x :=
        (((hw_space_smooth s hs).comp (contDiff_id.sub contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have h1 : Δ (v · t) x = Δ (fun z => nu • w (z - s • c) s) x + Δ (fun _ : ℝ³ => nu • c) x :=
        (hws.const_smul nu).laplacian_add contDiffAt_const
      rw [h1, InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero]
      change Δ (nu • fun z => w (z - s • c) s) x = nu • Δ (w · s) y
      rw [InnerProductSpace.laplacian_smul nu hws, laplacian_comp_sub_const (g := (w · s))]
    have hgrad_p : gradient (p · t) x = nu ^ 2 • gradient (q · s) y := by
      have hqt : DifferentiableAt ℝ (q · s) y :=
        (hq_space_smooth s hs).differentiable (by simp) y
      have hsub : DifferentiableAt ℝ (fun z => q (z - s • c) s) x :=
        hqt.comp x ((differentiableAt_id).sub (differentiableAt_const _))
      simp only [gradient, p]
      have hf : fderiv ℝ (fun z => nu ^ 2 * q (z - s • c) s) x =
          nu ^ 2 • fderiv ℝ (q · s) y := by
        simpa [smul_eq_mul] using
          (fderiv_fun_const_smul hsub (nu ^ 2)).trans (by rw [fderiv_comp_sub_const hqt])
      rw [hf, map_smul]
    have hpde_w := hw.navier_stokes y s hs
    simp only [Pi.zero_apply, add_zero, one_smul] at hpde_w
    rw [hdt_v, hconv_v, hlap_v, hgrad_p]
    simp only [Pi.zero_apply, add_zero, smul_smul, ← sq]
    have hcancel :
        (nu ^ 2 • derivWithin (w y ·) (Ici 0) s - nu ^ 2 • fderiv ℝ (w · s) y c) +
          (nu ^ 2 • fderiv ℝ (w · s) y (w y s) + nu ^ 2 • fderiv ℝ (w · s) y c) =
        nu ^ 2 • (derivWithin (w y ·) (Ici 0) s + fderiv ℝ (w · s) y (w y s)) := by
      rw [smul_add]; abel
    rw [hcancel, hpde_w, smul_sub]
  · -- Divergence-free
    simp only [divergence, hderiv_v x t ht]
    have hdw := hw.div_free (x - (nu * t) • c) (nu * t) (mul_nonneg hnu.le ht)
    simp only [divergence] at hdw
    change (LinearMap.trace ℝ ℝ³) (nu • (fderiv ℝ (w · (nu * t)) (x - (nu * t) • c)).toLinearMap) = 0
    rw [map_smul, hdw, smul_zero]
  · -- Initial condition
    simp only [v, mul_zero, zero_smul, sub_zero, hw.initial_condition x, smul_sub, smul_smul]
    rw [mul_one_div_cancel hnu.ne', one_smul, sub_add_cancel]
  · -- 1-periodicity of velocity
    simp only [v]
    have hadd : x + EuclideanSpace.single i 1 - (nu * t) • c =
        (x - (nu * t) • c) + EuclideanSpace.single i 1 := by abel
    have hper := hw.isOnePeriodic_velocity (nu * t) (mul_nonneg hnu.le ht) (x - (nu * t) • c) i
    dsimp only at hper
    rw [hadd, hper]
  · -- 1-periodicity of pressure
    simp only [p]
    have hadd : x + EuclideanSpace.single i 1 - (nu * t) • c =
        (x - (nu * t) • c) + EuclideanSpace.single i 1 := by abel
    have hper := hw.isOnePeriodic_pressure (nu * t) (mul_nonneg hnu.le ht) (x - (nu * t) • c) i
    dsimp only at hper
    rw [hadd, hper]

/-- H1: Beale-Kato-Majda vorticity continuation dichotomy for unit-viscosity zero-mean
periodic initial velocity fields on `ℝ³/ℤ³`. -/
def H1 : Prop :=
  ∀ w₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic w₀ → spatialMean w₀ = 0 →
    (∃ w q, NavierStokesExistenceAndSmoothnessPeriodic 1 w₀ 0 w q) ∨
    ∃ T > (0 : ℝ), ∃ (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ),
      LocalPeriodicSolution w₀ T w q ∧
      ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖curl3 (w · t) x‖

/-- H2: Uniform a priori spatial-gradient bound for local smooth unit-viscosity periodic
solutions with zero spatial mean on any finite interval `[0, T)`. -/
def H2 : Prop :=
  ∀ w₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic w₀ → spatialMean w₀ = 0 →
    ∀ T > (0 : ℝ), ∀ (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ),
      LocalPeriodicSolution w₀ T w q →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖fderiv ℝ (w · t) x‖ ≤ M

theorem main : H1 → H2 → type_of% @NavierStokes.navier_stokes_existence_and_smoothness_periodic := by
  intro h1 h2 nu hnu u₀ hu₀
  set u₁ : ℝ³ → ℝ³ := fun x => (1 / nu) • u₀ x
  set c : ℝ³ := spatialMean u₁
  set w₀ : ℝ³ → ℝ³ := fun x => (1 / nu) • u₀ x - c
  have hw₀ : InitialVelocityConditionPeriodic w₀ := initialPeriodic_rescale_shift hu₀ c
  have hu₁_cont : Continuous u₁ := (hu₀.smooth.continuous).const_smul (1 / nu)
  have hmean : spatialMean w₀ = 0 := spatialMean_sub_self hu₁_cont
  rcases h1 w₀ hw₀ hmean with ⟨w, q, hglob⟩ | ⟨T, hT, w, q, hloc, hblow⟩
  · exact ⟨_, _, galilean_rescale_periodic hnu c hglob⟩
  · obtain ⟨M, hM⟩ := h2 w₀ hw₀ hmean T hT w q hloc
    obtain ⟨x, t, ht, hgt⟩ := hblow (6 * M)
    have hcurl : ‖curl3 (w · t) x‖ ≤ 6 * ‖fderiv ℝ (w · t) x‖ := norm_curl3_le (w · t) x
    have hbd : ‖fderiv ℝ (w · t) x‖ ≤ M := hM x t ht
    linarith

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2
