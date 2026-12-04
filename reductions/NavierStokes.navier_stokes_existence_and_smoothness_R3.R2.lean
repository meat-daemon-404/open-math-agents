import FormalConjectures.Millennium.NavierStokes

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_R3.R2 of Existence And Smoothness Of The Navier-Stokes Equation - navier stokes existence and smoothness R3
-- Credit: @meat-daemon-404
-- Beale-Kato-Majda vorticity blowup dichotomy in the finite-energy class combined with exact viscosity rescaling symmetry on R^3.

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry NavierStokes
open scoped Laplacian

/-- The 3D vorticity (curl) `∇ × u` computed from the spatial Jacobian `fderiv ℝ u x`. -/
noncomputable def curl3 (u : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
    (fderiv ℝ u x (EuclideanSpace.single 1 1)).ofLp 2 -
      (fderiv ℝ u x (EuclideanSpace.single 2 1)).ofLp 1,
    (fderiv ℝ u x (EuclideanSpace.single 2 1)).ofLp 0 -
      (fderiv ℝ u x (EuclideanSpace.single 0 1)).ofLp 2,
    (fderiv ℝ u x (EuclideanSpace.single 0 1)).ofLp 1 -
      (fderiv ℝ u x (EuclideanSpace.single 1 1)).ofLp 0]

/-- A local smooth finite-energy solution to unit-viscosity unforced Navier-Stokes on `ℝ³ × [0, T)`. -/
def LocalRnSolution (u₁ : ℝ³ → ℝ³) (T : ℝ)
    (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ) : Prop :=
  (∀ x, ∀ t ∈ Ico 0 T,
    derivWithin (w x ·) (Ici 0) t + fderiv ℝ (w · t) x (w x t) =
      Δ (w · t) x - gradient (q · t) x) ∧
  (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (w · t) x = 0) ∧
  (∀ x, w x 0 = u₁ x) ∧
  ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T) ∧
  ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico 0 T) ∧
  (∀ t ∈ Ico 0 T, MemLp (‖w · t‖) 2) ∧
  (∃ E : ℝ, ∀ t ∈ Ico 0 T, (∫ x : ℝ³, ‖w x t‖ ^ 2) < E)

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

private lemma initialDecay_rescale {nu : ℝ} (hnu : nu > 0) {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) :
    InitialVelocityConditionDecay (fun x => (1 / nu) • u₀ x) where
  div_free x := by
    have hd : DifferentiableAt ℝ u₀ x := hu₀.smooth.differentiable (by simp) x
    rw [divergence_smul (1 / nu) hd, hu₀.div_free x, mul_zero]
  smooth := hu₀.smooth.const_smul (1 / nu)
  decay m K := by
    obtain ⟨C, hC⟩ := hu₀.decay m K
    refine ⟨(1 / nu) * C, fun x => ?_⟩
    have hsm : iteratedFDeriv ℝ m (fun y => (1 / nu) • u₀ y) x =
        (1 / nu) • iteratedFDeriv ℝ m u₀ x := by
      have hcd : ContDiffAt ℝ m u₀ x := (hu₀.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      change iteratedFDeriv ℝ m ((1 / nu) • u₀) x = (1 / nu) • iteratedFDeriv ℝ m u₀ x
      exact iteratedFDeriv_const_smul_apply (R := ℝ) hcd
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hnu)]
    have hmul : (1 / nu) * ‖iteratedFDeriv ℝ m u₀ x‖ ≤ (1 / nu) * (C / (1 + ‖x‖) ^ K) :=
      mul_le_mul_of_nonneg_left (hC x) (one_div_nonneg.mpr hnu.le)
    simpa [mul_div_assoc] using hmul

private lemma viscosity_rescale_R3 {nu : ℝ} (hnu : nu > 0) {u₀ : ℝ³ → ℝ³}
    {w : ℝ³ → ℝ → ℝ³} {q : ℝ³ → ℝ → ℝ}
    (hw : NavierStokesExistenceAndSmoothnessRn 1 (fun x => (1 / nu) • u₀ x) 0 w q) :
    NavierStokesExistenceAndSmoothnessRn nu u₀ 0
      (fun x t => nu • w x (nu * t))
      (fun x t => nu ^ 2 * q x (nu * t)) := by
  set v : ℝ³ → ℝ → ℝ³ := fun x t => nu • w x (nu * t)
  set p : ℝ³ → ℝ → ℝ := fun x t => nu ^ 2 * q x (nu * t)
  have hphi_smooth : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1, nu * z.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hphi_maps : MapsTo (fun z : ℝ³ × ℝ => (z.1, nu * z.2))
      (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    exact Set.mk_mem_prod (Set.mem_univ _) (mul_nonneg hnu.le ht)
  have hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0) :=
    (hw.velocity_smooth.comp hphi_smooth.contDiffOn hphi_maps).const_smul nu
  have hp_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ici 0) :=
    contDiffOn_const.mul (hw.pressure_smooth.comp hphi_smooth.contDiffOn hphi_maps)
  have hw_space_smooth : ∀ s ≥ 0, ContDiff ℝ ∞ (w · s) := fun s hs => by
    have h1 : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿w) (x, s)) univ :=
      hw.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => Set.mk_mem_prod (Set.mem_univ _) hs)
    exact contDiffOn_univ.mp h1
  have hq_space_smooth : ∀ s ≥ 0, ContDiff ℝ ∞ (q · s) := fun s hs => by
    have h1 : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿q) (x, s)) univ :=
      hw.pressure_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => Set.mk_mem_prod (Set.mem_univ _) hs)
    exact contDiffOn_univ.mp h1
  have hderiv_v : ∀ x, ∀ t ≥ 0,
      fderiv ℝ (v · t) x = nu • fderiv ℝ (w · (nu * t)) x := fun x t ht => by
    have hwt : DifferentiableAt ℝ (w · (nu * t)) x :=
      (hw_space_smooth (nu * t) (mul_nonneg hnu.le ht)).differentiable (by simp) x
    exact fderiv_fun_const_smul hwt nu
  refine
    { navier_stokes := fun x t ht => ?_
      div_free := fun x t ht => ?_
      initial_condition := fun x => ?_
      velocity_smooth := hv_smooth
      pressure_smooth := hp_smooth
      integrable := fun t ht => ?_
      globally_bounded_energy := ?_ }
  · -- PDE verification via viscosity rescaling
    set s : ℝ := nu * t
    have hs : s ≥ 0 := mul_nonneg hnu.le ht
    have hw_t_smooth : ContDiffOn ℝ ∞ (w x ·) (Ici 0) :=
      hw.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun t' ht' => Set.mk_mem_prod (Set.mem_univ _) ht')
    have hw_t_diff : DifferentiableWithinAt ℝ (w x ·) (Ici 0) s :=
      (hw_t_smooth s hs).differentiableWithinAt (by simp)
    have hmul : HasDerivWithinAt (fun t' : ℝ => nu * t') nu (Ici 0) t := by
      simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul nu
    have hcomp_t : HasDerivWithinAt (fun t' : ℝ => w x (nu * t'))
        (nu • derivWithin (w x ·) (Ici 0) s) (Ici 0) t :=
      hw_t_diff.hasDerivWithinAt.scomp t hmul (fun t' ht' => mul_nonneg hnu.le ht')
    have hv_t : HasDerivWithinAt (v x ·)
        (nu • (nu • derivWithin (w x ·) (Ici 0) s)) (Ici 0) t :=
      hcomp_t.const_smul nu
    have hdt_v : derivWithin (v x ·) (Ici 0) t = nu ^ 2 • derivWithin (w x ·) (Ici 0) s := by
      rw [hv_t.derivWithin (uniqueDiffOn_Ici 0 t ht), smul_smul, ← sq]
    have hconv_v : fderiv ℝ (v · t) x (v x t) = nu ^ 2 • fderiv ℝ (w · s) x (w x s) := by
      rw [hderiv_v x t ht]
      simp only [v, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul, sq]
      rfl
    have hlap_v : Δ (v · t) x = nu • Δ (w · s) x := by
      have hws : ContDiffAt ℝ 2 (w · s) x :=
        ((hw_space_smooth s hs).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      change Δ (nu • (w · s)) x = nu • Δ (w · s) x
      exact InnerProductSpace.laplacian_smul nu hws
    have hgrad_p : gradient (p · t) x = nu ^ 2 • gradient (q · s) x := by
      have hqt : DifferentiableAt ℝ (q · s) x :=
        (hq_space_smooth s hs).differentiable (by simp) x
      simp only [gradient, p]
      have hf : fderiv ℝ (fun z => nu ^ 2 * q z s) x = nu ^ 2 • fderiv ℝ (q · s) x := by
        simpa [smul_eq_mul] using fderiv_fun_const_smul hqt (nu ^ 2)
      rw [hf, map_smul]
    have hpde_w := hw.navier_stokes x s hs
    simp only [Pi.zero_apply, add_zero, one_smul] at hpde_w
    rw [hdt_v, hconv_v, hlap_v, hgrad_p]
    simp only [Pi.zero_apply, add_zero, smul_smul, ← sq]
    rw [← smul_add, hpde_w, smul_sub]
  · -- Divergence-free
    simp only [divergence, hderiv_v x t ht]
    have hdw := hw.div_free x (nu * t) (mul_nonneg hnu.le ht)
    simp only [divergence] at hdw
    change (LinearMap.trace ℝ ℝ³) (nu • (fderiv ℝ (w · (nu * t)) x).toLinearMap) = 0
    rw [map_smul, hdw, smul_zero]
  · -- Initial condition
    simp only [v, mul_zero, hw.initial_condition x, smul_smul]
    rw [mul_one_div_cancel hnu.ne', one_smul]
  · -- L^2 integrability
    have hmem := hw.integrable (nu * t) (mul_nonneg hnu.le ht)
    have heq : (fun x : ℝ³ => ‖v x t‖) = fun x => nu * ‖w x (nu * t)‖ := by
      ext x
      simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos hnu]
    rw [heq]
    exact hmem.const_mul nu
  · -- Globally bounded kinetic energy
    obtain ⟨E₀, hE₀⟩ := hw.globally_bounded_energy
    refine ⟨nu ^ 2 * E₀, fun t ht => ?_⟩
    have heq : (fun x : ℝ³ => ‖v x t‖ ^ 2) = fun x => nu ^ 2 * ‖w x (nu * t)‖ ^ 2 := by
      ext x
      simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos hnu, mul_pow]
    rw [heq, integral_const_mul]
    exact mul_lt_mul_of_pos_left (hE₀ (nu * t) (mul_nonneg hnu.le ht)) (sq_pos_of_pos hnu)

/-- H1: Beale-Kato-Majda vorticity continuation dichotomy for unit-viscosity unforced
Navier-Stokes with Schwartz-decay initial data on `ℝ³`. -/
def H1 : Prop :=
  ∀ u₁ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₁ →
    (∃ w q, NavierStokesExistenceAndSmoothnessRn 1 u₁ 0 w q) ∨
    ∃ T > (0 : ℝ), ∃ (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ),
      LocalRnSolution u₁ T w q ∧
      ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖curl3 (w · t) x‖

/-- H2: Uniform a priori spatial-gradient bound for local smooth finite-energy unit-viscosity
solutions on `ℝ³ × [0, T)`. -/
def H2 : Prop :=
  ∀ u₁ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₁ →
    ∀ T > (0 : ℝ), ∀ (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ),
      LocalRnSolution u₁ T w q →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖fderiv ℝ (w · t) x‖ ≤ M

theorem main : H1 → H2 → type_of% @NavierStokes.navier_stokes_existence_and_smoothness_R3 := by
  intro h1 h2 nu hnu u₀ hu₀
  set u₁ : ℝ³ → ℝ³ := fun x => (1 / nu) • u₀ x
  have hu₁ : InitialVelocityConditionDecay u₁ := initialDecay_rescale hnu hu₀
  rcases h1 u₁ hu₁ with ⟨w, q, hglob⟩ | ⟨T, hT, w, q, hloc, hblow⟩
  · exact ⟨_, _, viscosity_rescale_R3 hnu hglob⟩
  · obtain ⟨M, hM⟩ := h2 u₁ hu₁ T hT w q hloc
    obtain ⟨x, t, ht, hgt⟩ := hblow (6 * M)
    have hcurl : ‖curl3 (w · t) x‖ ≤ 6 * ‖fderiv ℝ (w · t) x‖ := norm_curl3_le (w · t) x
    have hbd : ‖fderiv ℝ (w · t) x‖ ≤ M := hM x t ht
    linarith

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2
