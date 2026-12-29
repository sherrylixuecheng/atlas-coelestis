import Coelestis.AMOPhysics.DopplerMolassesDiffusionLimitAssembly
import Coelestis.Nonequilibrium.OrnsteinUhlenbeck
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# AM-14 · Integrated recoil limit and weak Gaussian equilibrium

In the six-beam weak-saturation model, the exact generator of small
recoils converges after acceleration by the inverse squared recoil
scale. For compactly supported real `C²` tests we pass this pointwise
limit through integration against an arbitrary fixed finite Borel
measure on the momentum axis. The finite kick set gives one compact
momentum support near zero recoil scale. The joint second derivative
of the actual unscaled generator gives the uniform bound on this
support by Taylor's theorem.

At red detuning, the limiting Ornstein–Uhlenbeck generator annihilates
the corresponding centered Gaussian in the weak stationary equation.
Thus the exact recoil generator's expectation under that Gaussian
tends to zero. The variance divided by mass is the Doppler energy.
No time evolution of laws or convergence of invariant laws is claimed.
Catalogue id: AM-14.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- The actual weak-saturation generator at recoil scale `ε` with
time acceleration `ε⁻²`, as a function of momentum. -/
noncomputable def molassesScaledGenerator {ι : Type*} [Fintype ι]
    (ℏ Γ k s δ M : ℝ) (w u : ι → ℝ) (f : ℝ → ℝ) (ε p : ℝ) : ℝ :=
  molassesJumpGenerator (molassesExactBeamRate Γ k s δ M ε) (ε * ℏ) k w u f p / ε ^ 2

private lemma molasses_parameter_deriv (G : ℝ × ℝ → ℝ) (hG : Differentiable ℝ G)
    (ε p : ℝ) :
    deriv (fun t => G (t, p)) ε = fderiv ℝ G (ε, p) (1, 0) := by
  have hLine := (hasDerivAt_id' ε).prodMk (hasDerivAt_const ε p)
  exact (((hG (ε, p)).hasFDerivAt).comp_hasDerivAt ε hLine).deriv

private lemma molasses_quadratic_bound (G : ℝ × ℝ → ℝ) (R : ℝ)
    (hG : ContDiff ℝ 2 G) (hZero : ∀ p, G (0, p) = 0)
    (hLimit : ∀ p, ∃ L : ℝ, Tendsto (fun ε => G (ε, p) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Metric.closedBall 0 R,
      ‖G (ε, p) / ε ^ 2‖ ≤ C := by
  let V (z : ℝ × ℝ) := fderiv ℝ G z (1, 0)
  let W (z : ℝ × ℝ) := fderiv ℝ V z (1, 0)
  have hV : ContDiff ℝ 1 V :=
    (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hW : Continuous W :=
    ((hV.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  have hPart (p : ℝ) : deriv (fun ε => G (ε, p)) = fun ε => V (ε, p) :=
    funext fun ε => molasses_parameter_deriv G (hG.differentiable (by norm_num)) ε p
  have hPart₂ (ε p : ℝ) : iteratedDeriv 2 (fun t => G (t, p)) ε = W (ε, p) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hPart]
    exact molasses_parameter_deriv V (hV.differentiable (by norm_num)) ε p
  have hSlice (p : ℝ) : ContDiff ℝ 2 (fun ε => G (ε, p)) :=
    hG.comp (contDiff_id.prodMk contDiff_const)
  have hFirst (p : ℝ) : deriv (fun ε => G (ε, p)) 0 = 0 := by
    have hDiff := (hSlice p).differentiable (by norm_num) (0 : ℝ)
    have hSlope : Tendsto (fun ε => G (ε, p) / ε) (𝓝[>] (0 : ℝ))
        (𝓝 (deriv (fun ε => G (ε, p)) 0)) := by
      simpa only [zero_add, hZero p, sub_zero, smul_eq_mul, ← div_eq_inv_mul]
        using hDiff.hasDerivAt.tendsto_slope_zero_right
    obtain ⟨L, hL⟩ := hLimit p
    have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hVanishing : Tendsto (fun ε => ε * (G (ε, p) / ε ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using hId.mul hL
    have hNear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    refine tendsto_nhds_unique hSlope (hVanishing.congr' (hNear.mono fun ε hε => ?_))
    have hε' : 0 < ε := hε
    field_simp [hε'.ne']
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ) R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hW.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro ε hε p hp
  have hεpos : 0 < ε := hε.1
  obtain ⟨t, ht, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (ne_of_lt hεpos)
      (hSlice p).contDiffOn
  have hDerivativeWithin : derivWithin (fun t => G (t, p)) (uIcc (0 : ℝ) ε) 0 = 0 := by
    rw [DifferentiableAt.derivWithin ((hSlice p).differentiable (by norm_num) 0)
      ((uniqueDiffOn_uIcc (ne_of_lt hεpos)) 0 left_mem_uIcc), hFirst]
  have hPolynomial : taylorWithinEval (fun t => G (t, p)) 1 (uIcc (0 : ℝ) ε) 0 ε = 0 := by
    rw [taylorWithinEval_succ (fun t => G (t, p)) 0]
    simp [iteratedDerivWithin_one, hDerivativeWithin, hZero p]
  have hTaylor' : G (ε, p) = W (t, p) * ε ^ 2 / 2 := by
    rw [hPolynomial, sub_zero, hPart₂, sub_zero] at hTaylor
    norm_num at hTaylor
    exact hTaylor
  have ht' : t ∈ Ioo (0 : ℝ) ε := by simpa only [uIoo_of_le hεpos.le] using ht
  have hBound := hC (t, p) (show (t, p) ∈ K from ⟨⟨ht'.1.le, ht'.2.le.trans hε.2⟩, hp⟩)
  have hQuotient : G (ε, p) / ε ^ 2 = W (t, p) / 2 := by
    rw [hTaylor']
    field_simp [hεpos.ne']
  rw [hQuotient, norm_div]
  have hBound' : ‖W (t, p)‖ ≤ max C 0 := hBound.trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  linarith [norm_nonneg (W (t, p))]

/-- The accelerated generator on a compactly supported smooth test
is integrable at each positive scale and its expectation converges
against every fixed finite measure, with domination derived from
the recoil model. -/
theorem molasses_jump_generator_integral_diffusion_limit {ι : Type*} [Fintype ι]
    (ℏ Γ k s δ M : ℝ) (w u : ι → ℝ) (f : ℝ → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hRed : δ < 0) (hMass : 0 < M) (hWeight : ∀ j, 0 ≤ w j)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0)
    (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3)
    (hf : ContDiff ℝ 2 f) (hSupport : HasCompactSupport f) :
    (∀ ε > 0, Integrable (molassesScaledGenerator ℏ Γ k s δ M w u f ε) μ) ∧
    Tendsto (fun ε => ∫ p, molassesScaledGenerator ℏ Γ k s δ M w u f ε p ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, -(dopplerFriction ℏ Γ k s δ / M) * p * deriv f p +
        2 * beamScatteringRate Γ s δ * (ℏ * k) ^ 2 * deriv (deriv f) p ∂μ)) := by
  let G (z : ℝ × ℝ) :=
    molassesJumpGenerator (molassesExactBeamRate Γ k s δ M z.1) (z.1 * ℏ) k w u f z.2
  let L (p : ℝ) :=
    -(dopplerFriction ℏ Γ k s δ / M) * p * deriv f p +
      2 * beamScatteringRate Γ s δ * (ℏ * k) ^ 2 * deriv (deriv f) p
  let kick (b : Fin 6) (j : ι) := ℏ * k * molassesBeamAxial b + ℏ * k * u j
  let B := ∑ b : Fin 6, ∑ j : ι, ‖kick b j‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKickBound (b : Fin 6) (j : ι) : ‖kick b j‖ ≤ B := by
    have hOne : ‖kick b j‖ ≤ ∑ l : ι, ‖kick b l‖ :=
      Finset.single_le_sum (fun l _ => norm_nonneg (kick b l)) (Finset.mem_univ j)
    apply hOne.trans
    exact Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun m _ => norm_nonneg (kick l m)))
      (Finset.mem_univ b)
  have hG : ContDiff ℝ 2 G := by
    unfold G molassesJumpGenerator
    refine ContDiff.sum fun b _ => ?_
    have hDetuning : ContDiff ℝ 2
        (fun z : ℝ × ℝ => δ - k * molassesBeamAxial b * (z.1 * z.2 / M)) := by fun_prop
    have hRate : ContDiff ℝ 2 (fun z : ℝ × ℝ => molassesExactBeamRate Γ k s δ M z.1 z.2 b) := by
      let den (z : ℝ × ℝ) := 1 + (2 * (δ - k * molassesBeamAxial b * (z.1 * z.2 / M)) / Γ) ^ 2
      have hDen : ContDiff ℝ 2 den := by
        dsimp only [den]
        exact contDiff_const.add (((contDiff_const.mul hDetuning).div_const Γ).pow 2)
      unfold molassesExactBeamRate beamScatteringRate
      exact contDiff_const.mul (hDen.inv fun z => by dsimp only [den]; positivity)
    refine hRate.mul (ContDiff.sum fun j _ => contDiff_const.mul ?_)
    have hShift : ContDiff ℝ 2 (fun z : ℝ × ℝ =>
        z.2 + (z.1 * ℏ * k * molassesBeamAxial b + z.1 * ℏ * k * u j)) := by fun_prop
    exact (hf.comp hShift).sub (hf.comp contDiff_snd)
  have hG0 (p : ℝ) : G (0, p) = 0 := by
    simp [G, molassesJumpGenerator]
  have hPoint (p : ℝ) : Tendsto (fun ε => G (ε, p) / ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (L p)) :=
    molasses_jump_generator_diffusion_limit ℏ Γ k s δ M p w u f hPlanck hLinewidth hWave
      hIntensity hRed hMass hWeight hSum hMean hSecond hf
  have hComp : IsCompact (tsupport f) := hSupport
  obtain ⟨R, _, hR⟩ := hComp.isBounded.subset_closedBall_lt (0 : ℝ) 0
  have hOutside (ε p : ℝ) (hp : p ∉ Metric.closedBall 0 (R + ‖ε‖ * B)) : G (ε, p) = 0 := by
    have hFar : R + ‖ε‖ * B < ‖p‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hp
    have hF0 (x : ℝ) (hx : R < ‖x‖) : f x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hIn := hR h
      have hNorm : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hIn
      exact hx.not_ge hNorm
    have hAtP : f p = 0 := hF0 p (lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hB)) hFar)
    have hShifted (b : Fin 6) (j : ι) : f (p + ε * kick b j) = 0 := by
      apply hF0
      have hDist : ‖p‖ ≤ ‖p + ε * kick b j‖ + ‖ε * kick b j‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (p + ε * kick b j) (ε * kick b j)
      have hShiftBound : ‖ε * kick b j‖ ≤ ‖ε‖ * B := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hKickBound b j) (norm_nonneg _)
      linarith
    unfold G molassesJumpGenerator
    apply Finset.sum_eq_zero
    intro b _
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    have hKickScale : ε * ℏ * k * molassesBeamAxial b + ε * ℏ * k * u j = ε * kick b j := by
      dsimp only [kick]
      ring
    change w j * (f (p + (ε * ℏ * k * molassesBeamAxial b + ε * ℏ * k * u j)) - f p) = 0
    rw [hKickScale, hShifted, hAtP, sub_self, mul_zero]
  have hCont (ε : ℝ) : Continuous (molassesScaledGenerator ℏ Γ k s δ M w u f ε) := by
    change Continuous (fun p => G (ε, p) / ε ^ 2)
    exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).div_const _
  have hIntegrable (ε : ℝ) : Integrable (molassesScaledGenerator ℏ Γ k s δ M w u f ε) μ := by
    refine (hCont ε).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + ‖ε‖ * B))
    intro p hp
    by_contra hOut
    apply hp
    change G (ε, p) / ε ^ 2 = 0
    rw [hOutside ε p hOut, zero_div]
  refine ⟨fun ε _ => hIntegrable ε, ?_⟩
  obtain ⟨C, hC, hBound⟩ := molasses_quadratic_bound G (R + B) hG hG0
    (fun p => ⟨L p, hPoint p⟩)
  have hNear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => C) (.of_forall fun ε => (hCont ε).aestronglyMeasurable)
    (hNear.mono fun ε hε => .of_forall fun p => ?_) (integrable_const C) (.of_forall hPoint)
  change ‖G (ε, p) / ε ^ 2‖ ≤ C
  by_cases hp : p ∈ Metric.closedBall 0 (R + B)
  · exact hBound ε hε p hp
  · have hOut : p ∉ Metric.closedBall 0 (R + ‖ε‖ * B) := by
      have hεNorm : ‖ε‖ ≤ 1 := by
        rw [Real.norm_of_nonneg hε.1.le]
        exact hε.2
      have hRadius : R + ‖ε‖ * B ≤ R + B := by
        linarith [mul_le_of_le_one_left hB hεNorm]
      intro hIn
      exact hp (Metric.closedBall_subset_closedBall hRadius hIn)
    rw [hOutside ε p hOut, zero_div, norm_zero]
    exact hC

/-- The normalized limiting Gaussian has the calibrated Doppler
kinetic energy and is weakly stationary for the limiting generator.
The actual scaled recoil generator has vanishing expectation in the
limit against that fixed density. -/
theorem molasses_jump_generator_gaussian_weak_equilibrium {ι : Type*} [Fintype ι]
    (ℏ Γ k s δ M : ℝ) (w u : ι → ℝ) (f : ℝ → ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hRed : δ < 0) (hMass : 0 < M) (hWeight : ∀ j, 0 ≤ w j)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0)
    (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3)
    (hf : ContDiff ℝ 2 f) (hSupport : HasCompactSupport f) :
    let γ := dopplerFriction ℏ Γ k s δ / M
    let D := 2 * beamScatteringRate Γ s δ * (ℏ * k) ^ 2
    let ρ := Coelestis.Nonequilibrium.ouStationaryDensity γ D
    (∫ p, ρ p) = 1 ∧
    (∫ p, p ^ 2 * ρ p) / M = dopplerThermalEnergy ℏ Γ δ ∧
    (∫ p, ρ p * (-γ * p * deriv f p + D * deriv (deriv f) p)) = 0 ∧
    Tendsto (fun ε => ∫ p, ρ p * molassesScaledGenerator ℏ Γ k s δ M w u f ε p)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let β := dopplerFriction ℏ Γ k s δ
  let γ := β / M
  let D := 2 * beamScatteringRate Γ s δ * (ℏ * k) ^ 2
  let ρ := Coelestis.Nonequilibrium.ouStationaryDensity γ D
  have hβ : 0 < β := (doppler_friction_pos_iff ℏ Γ k s δ hPlanck hLinewidth hWave hIntensity).2 hRed
  have hγ : 0 < γ := div_pos hβ hMass
  have hD : 0 < D := by dsimp only [D, beamScatteringRate]; positivity
  have hρC : ContDiff ℝ 2 ρ :=
    (Coelestis.Nonequilibrium.ouStationaryDensity_fokkerPlanck hγ hD 0).1
  have hρPos (p : ℝ) : 0 < ρ p := Coelestis.Nonequilibrium.ouStationaryDensity_pos hγ hD p
  have hρMass : ∫ p, ρ p = 1 := Coelestis.Nonequilibrium.ouStationaryDensity_integral hγ hD
  have hEnergy : (∫ p, p ^ 2 * ρ p) / M = dopplerThermalEnergy ℏ Γ δ := by
    calc
      _ = D / γ / M := congrArg (fun x : ℝ => x / M)
        (Coelestis.Nonequilibrium.ouStationaryDensity_variance hγ hD)
      _ = D / β := by dsimp only [γ]; field_simp [hβ.ne', hMass.ne']
      _ = _ := by
        apply doppler_thermal_energy_of_balance ℏ Γ k s δ D (D / β) hPlanck hLinewidth
          hWave hIntensity hRed
        · dsimp only [D, beamScatteringRate]
          ring
        · exact (mul_div_cancel₀ D hβ.ne').symm
  have hF₁ : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hF₂ : Continuous (deriv (deriv f)) := (hF₁.deriv' (n := 0)).continuous
  have hρ₁ : Continuous (deriv ρ) := (hρC.deriv' (n := 1)).continuous
  have hInt₂ : Integrable (ρ * deriv (deriv f)) :=
    (hρC.continuous.mul hF₂).integrable_of_hasCompactSupport hSupport.deriv.deriv.mul_left
  have hIntMixed : Integrable (deriv ρ * deriv f) :=
    (hρ₁.mul hF₁.continuous).integrable_of_hasCompactSupport hSupport.deriv.mul_left
  have hIntProduct : Integrable (ρ * deriv f) :=
    (hρC.continuous.mul hF₁.continuous).integrable_of_hasCompactSupport hSupport.deriv.mul_left
  have hIBP : ∫ p, ρ p * deriv (deriv f) p = -(∫ p, deriv ρ p * deriv f p) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun p _ => (hρC.differentiable (by norm_num) p).hasDerivAt)
      (fun p _ => (hF₁.differentiable (by norm_num) p).hasDerivAt) hInt₂ hIntMixed hIntProduct
  have hStationary : ∫ p, ρ p * (-γ * p * deriv f p + D * deriv (deriv f) p) = 0 := by
    have hProduct (p : ℝ) :
        ρ p * (-γ * p * deriv f p + D * deriv (deriv f) p) =
          D * ((ρ * deriv (deriv f)) p + (deriv ρ * deriv f) p) := by
      simp only [Pi.mul_apply]
      have hFlux : γ * p * ρ p + D * deriv ρ p = 0 :=
        Coelestis.Nonequilibrium.ouStationaryDensity_zero_flux hγ hD p
      linear_combination -(deriv f p) * hFlux
    simp_rw [hProduct]
    rw [integral_const_mul, integral_add hInt₂ hIntMixed]
    change D * ((∫ p, ρ p * deriv (deriv f) p) + (∫ p, deriv ρ p * deriv f p)) = 0
    rw [hIBP, neg_add_cancel, mul_zero]
  let μ : Measure ℝ := volume.withDensity (fun p => ENNReal.ofReal (ρ p))
  have hρInt : Integrable ρ := by
    by_contra h
    rw [integral_undef h] at hρMass
    norm_num at hρMass
  have hNonneg : ∀ p, 0 ≤ ρ p := fun p => (hρPos p).le
  have : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal hρInt (.of_forall hNonneg), hρMass]
    exact ENNReal.ofReal_lt_top.ne
  have hDensityIntegral (g : ℝ → ℝ) : ∫ p, g p ∂μ = ∫ p, ρ p * g p := by
    change (∫ p, g p ∂volume.withDensity (fun x => ENNReal.ofReal (ρ x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hρC.continuous.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hNonneg _), smul_eq_mul]
  have hLimit :=
    (molasses_jump_generator_integral_diffusion_limit ℏ Γ k s δ M w u f μ hPlanck hLinewidth
      hWave hIntensity hRed hMass hWeight hSum hMean hSecond hf hSupport).2
  simp_rw [hDensityIntegral] at hLimit
  change Tendsto (fun ε => ∫ p, ρ p * molassesScaledGenerator ℏ Γ k s δ M w u f ε p)
    (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, ρ p * (-γ * p * deriv f p + D * deriv (deriv f) p))) at hLimit
  rw [hStationary] at hLimit
  exact ⟨hρMass, hEnergy, hStationary, hLimit⟩

end Coelestis.AMOPhysics
