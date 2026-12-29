import Coelestis.Elasticity.BoussinesqNormalMode
import Coelestis.Elasticity.BoussinesqPlanarKernelFourier
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# EA-22 · The surface trace of inward Boussinesq mode superposition

The surface is the Euclidean complex plane, depth is nonnegative, and angular
wavenumber is `2π ‖ξ‖` in Mathlib's cycles convention. Take a measurable bounded
integrable pressure with integrable Fourier transform. Translation of the pressure
test in the weak Fourier identity identifies the inverse-frequency displacement
with the physical inverse-distance convolution.

Superpose the decaying inward modes with the actual Fourier amplitudes of the
pressure. A common integrable majorant is a material constant times
`‖p̂(ξ)‖/‖ξ‖`, for all nonnegative depths and almost every frequency. Near zero,
inverse radius is locally integrable in two dimensions and the pressure transform
is bounded. At infinity the transform is integrable. The single zero-frequency
point has measure zero. Dominated convergence yields both the surface trace and
depth decay. The complex displacement carries Fourier amplitudes; for real
pressure its surface trace is real.

This is the inward displacement superposition and its surface trace. Establishing
the coupled Cartesian PDE and the complete traction conditions under pressure
superposition requires differentiating the mode integrals and controlling the
resulting traces.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace Coelestis.Elasticity

/-- The planar load spectrum in the inverse Fourier synthesis of the inward mode. -/
noncomputable def boussinesqInwardSpectrum (lam μ : ℝ) (p : ℂ → ℝ) (x : ℂ)
    (z : ℝ) (ξ : ℂ) : ℂ :=
  (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 (fun y => Complex.ofReal (p y)) ξ *
    Complex.ofReal (boussinesqInwardMode lam μ (2 * π * ‖ξ‖) 1 z)

/-- The inward displacement synthesized from the depth-dependent normal modes. -/
noncomputable def boussinesqInwardSuperposition (lam μ : ℝ) (p : ℂ → ℝ)
    (x : ℂ) (z : ℝ) : ℂ :=
  ∫ ξ : ℂ, boussinesqInwardSpectrum lam μ p x z ξ

/-- The surface convolution and inverse-frequency synthesis agree given a
weighted spectral moment, including for the unsmoothed Hertz pressure. -/
theorem boussinesq_inverse_radius_convolution_fourier_of_weighted {p : ℂ → ℂ} (hp : Measurable p)
    (hInt : Integrable p) (hWeighted : Integrable (fun ξ : ℂ => ‖𝓕 p ξ‖ * ‖ξ‖⁻¹)) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ y, ‖p y‖ ≤ M) (x : ℂ) :
    Integrable (fun y : ℂ => p y * Complex.ofReal (‖y - x‖⁻¹)) ∧
    (∫ y : ℂ, p y * Complex.ofReal (‖y - x‖⁻¹)) =
      ∫ ξ : ℂ, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 p ξ * Complex.ofReal (‖ξ‖⁻¹) := by
  let q := fun y : ℂ => p (y + x)
  have hqMeas : Measurable q := hp.comp (measurable_id.add measurable_const)
  have hqInt : Integrable q := hInt.comp_add_right x
  have hFourierMeas : Measurable (𝓕 p) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hInt).measurable
  have hqHat :
      𝓕 q = fun ξ : ℂ => (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 p ξ := by
    change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ) q =
      fun ξ => (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) *
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ) p ξ
    simpa only [q, Function.comp_def, Circle.smul_def, smul_eq_mul, innerₗ_apply_apply] using
      (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℂ) p x)
  have hqWeighted : Integrable (fun ξ : ℂ => ‖𝓕 q ξ‖ * ‖ξ‖⁻¹) := by
    simpa only [hqHat, norm_mul, Circle.norm_coe, one_mul] using hWeighted
  have hqKernel : Integrable (fun y : ℂ => q y * Complex.ofReal (‖y‖⁻¹)) := by
    have hMajor := boussinesq_weighted_inverse_radius_integrable hqMeas hqInt hM
      (fun y => hBound (y + x))
    refine hMajor.mono'
      (hqMeas.mul (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.inv))).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
  have hPhysical : Integrable (fun y : ℂ => p y * Complex.ofReal (‖y - x‖⁻¹)) := by
    simpa [q, sub_eq_add_neg, add_assoc] using hqKernel.comp_add_right (-x)
  have hWeak := boussinesq_planar_kernel_weak_fourier_of_weighted hqMeas hqInt hqWeighted hM
    (fun y => hBound (y + x))
  rw [hqHat] at hWeak
  refine ⟨hPhysical, ?_⟩
  calc
    (∫ y : ℂ, p y * Complex.ofReal (‖y - x‖⁻¹)) =
        ∫ y : ℂ, q y * Complex.ofReal (‖y‖⁻¹) := by
      simpa only [q, add_sub_cancel_right] using
        (integral_add_right_eq_self (fun y : ℂ => p y * Complex.ofReal (‖y - x‖⁻¹)) x).symm
    _ = _ := hWeak

/-- The convolution with inverse radius is absolutely convergent and equals the
inverse Fourier synthesis of the reciprocal-frequency multiplier. -/
theorem boussinesq_inverse_radius_convolution_fourier {p : ℂ → ℂ} (hp : Measurable p)
    (hInt : Integrable p) (hFourierInt : Integrable (𝓕 p)) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ y, ‖p y‖ ≤ M) (x : ℂ) :
    Integrable (fun y : ℂ => p y * Complex.ofReal (‖y - x‖⁻¹)) ∧
    (∫ y : ℂ, p y * Complex.ofReal (‖y - x‖⁻¹)) =
      ∫ ξ : ℂ, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 p ξ * Complex.ofReal (‖ξ‖⁻¹) := by
  have hHat : Continuous (𝓕 p) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hInt
  have hWeighted := boussinesq_weighted_inverse_radius_integrable hHat.measurable hFourierInt
    (integral_nonneg fun _ => norm_nonneg _) (Real.norm_fourier_le_integral_norm p)
  exact boussinesq_inverse_radius_convolution_fourier_of_weighted hp hInt hWeighted hM hBound x

private lemma boussinesq_inward_mode_bound {lam μ k z : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hk : 0 < k) (hz : 0 ≤ z) :
    0 ≤ boussinesqInwardMode lam μ k 1 z ∧
      boussinesqInwardMode lam μ k 1 z ≤
        ((lam + 2 * μ) / (2 * μ * (lam + μ)) + (2 * μ)⁻¹) / k := by
  let A := (lam + 2 * μ) / (2 * μ * (lam + μ))
  let B := (2 * μ)⁻¹
  have hNum : 0 < lam + 2 * μ := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hMode : boussinesqInwardMode lam μ k 1 z = (A / k + B * z) * exp (-(k * z)) := by
    unfold boussinesqInwardMode A B
    simp only [neg_mul]
    field_simp [hμ.ne', hLamμ.ne', hk.ne'] <;> ring
  have hExp : exp (-(k * z)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk.le hz))
  have hExpLin : z * exp (-(k * z)) ≤ k⁻¹ := by
    have h := mul_le_mul_of_nonneg_right
      (show k * z ≤ exp (k * z) by linarith [Real.add_one_le_exp (k * z)])
      (exp_pos (-(k * z))).le
    rw [← exp_add, add_neg_cancel, exp_zero, mul_assoc] at h
    rw [← one_div]
    apply (le_div_iff₀ hk).2
    simpa only [mul_comm _ k] using h
  rw [hMode]
  refine ⟨by positivity, ?_⟩
  rw [add_mul, mul_assoc, add_div, div_eq_mul_inv B]
  exact add_le_add (mul_le_of_le_one_right (div_nonneg hA hk.le) hExp)
    (mul_le_mul_of_nonneg_left hExpLin hB)

/-- Inward superposition, surface law and depth decay using only the
inverse-radius weighted spectral integrability of the load. -/
theorem boussinesq_inward_superposition_trace_of_weighted {lam μ E ν : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hE : 0 < E)
    (hYoung : E = 2 * μ * (1 + ν)) (hLame : (1 - 2 * ν) * lam = 2 * μ * ν)
    {p : ℂ → ℝ} (hp : Measurable p) (hInt : Integrable p)
    (hWeighted : Integrable (fun ξ : ℂ => ‖𝓕 (fun y => Complex.ofReal (p y)) ξ‖ * ‖ξ‖⁻¹)) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ y, |p y| ≤ M) (x : ℂ) :
    let u := boussinesqInwardSuperposition lam μ p x
    let trace := Complex.ofReal ((1 - ν ^ 2) / (π * E) * ∫ y : ℂ, p y * ‖y - x‖⁻¹)
    (∀ z, 0 ≤ z → Integrable (boussinesqInwardSpectrum lam μ p x z)) ∧
      u 0 = trace ∧ Tendsto u (𝓝[≥] (0 : ℝ)) (𝓝 trace) ∧ Tendsto u atTop (𝓝 0) := by
  let pc := fun y : ℂ => Complex.ofReal (p y)
  let G := boussinesqInwardSpectrum lam μ p x
  let u := boussinesqInwardSuperposition lam μ p x
  let trace := Complex.ofReal ((1 - ν ^ 2) / (π * E) * ∫ y : ℂ, p y * ‖y - x‖⁻¹)
  let C := ((lam + 2 * μ) / (2 * μ * (lam + μ)) + (2 * μ)⁻¹) / (2 * π)
  have hpcMeas : Measurable pc := Complex.continuous_ofReal.measurable.comp hp
  have hpcInt : Integrable pc := hInt.norm.mono' hpcMeas.aestronglyMeasurable
    (ae_of_all _ fun y => by simp [pc, Complex.norm_real])
  have hHatCont : Continuous (𝓕 pc) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hpcInt
  have hMajor : Integrable (fun ξ : ℂ => C * (‖𝓕 pc ξ‖ * ‖ξ‖⁻¹)) :=
    hWeighted.const_mul C
  have hGMeas (z : ℝ) : Measurable (G z) := by
    unfold G boussinesqInwardSpectrum
    have hPhase : Measurable (fun ξ : ℂ => (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ)) :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id))).measurable
    have hCoeff :
        Measurable (fun ξ : ℂ => Complex.ofReal (boussinesqInwardMode lam μ (2 * π * ‖ξ‖) 1 z)) := by
      unfold boussinesqInwardMode
      fun_prop
    exact (hPhase.mul hHatCont.measurable).mul hCoeff
  have hAway : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by
    simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  have hBoundAE (z : ℝ) (hz : 0 ≤ z) : ∀ᵐ ξ : ℂ ∂volume, ‖G z ξ‖ ≤ C * (‖𝓕 pc ξ‖ * ‖ξ‖⁻¹) := by
    filter_upwards [hAway] with ξ hξ
    have hξPos := norm_pos_iff.mpr hξ
    have hk : 0 < 2 * π * ‖ξ‖ := by positivity
    have hMode := boussinesq_inward_mode_bound hμ hLamμ hk hz
    have hCoeff : boussinesqInwardMode lam μ (2 * π * ‖ξ‖) 1 z ≤ C * ‖ξ‖⁻¹ := by
      calc
        _ ≤ ((lam + 2 * μ) / (2 * μ * (lam + μ)) + (2 * μ)⁻¹) / (2 * π * ‖ξ‖) := hMode.2
        _ = _ := by unfold C; rw [← div_div, div_eq_mul_inv]
    change ‖(Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 pc ξ *
      Complex.ofReal (boussinesqInwardMode lam μ (2 * π * ‖ξ‖) 1 z)‖ ≤ _
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_of_nonneg hMode.1]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hCoeff (norm_nonneg _)
  have hIntG (z : ℝ) (hz : 0 ≤ z) : Integrable (G z) :=
    hMajor.mono' (hGMeas z).aestronglyMeasurable (hBoundAE z hz)
  have hAtSurface : u 0 = trace := by
    let A := (1 - ν ^ 2) / (π * E)
    have hConvolution := (boussinesq_inverse_radius_convolution_fourier_of_weighted hpcMeas hpcInt hWeighted
      hM (fun y => by simpa [pc, Complex.norm_real, Real.norm_eq_abs] using hBound y) x).2
    change (∫ ξ : ℂ, G 0 ξ) = Complex.ofReal (A * ∫ y : ℂ, p y * ‖y - x‖⁻¹)
    calc
      (∫ ξ : ℂ, G 0 ξ) =
          ∫ ξ : ℂ, (A : ℂ) *
            ((Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 pc ξ * Complex.ofReal (‖ξ‖⁻¹)) := by
            apply integral_congr_ae
            filter_upwards [hAway] with ξ hξ
            have hξPos := norm_pos_iff.mpr hξ
            have hk : 0 < 2 * π * ‖ξ‖ := by positivity
            have hSurface : boussinesqInwardMode lam μ (2 * π * ‖ξ‖) 1 0 = A * ‖ξ‖⁻¹ := by
              rw [boussinesq_normal_mode_young hμ hLamμ hE hk hYoung hLame]
              unfold A
              field_simp [hE.ne', pi_ne_zero, hξPos.ne'] <;> ring
            change (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 pc ξ *
              Complex.ofReal (boussinesqInwardMode lam μ (2 * π * ‖ξ‖) 1 0) = _
            rw [hSurface, Complex.ofReal_mul]
            ring
      _ = (A : ℂ) * ∫ y : ℂ, pc y * Complex.ofReal (‖y - x‖⁻¹) := by
        rw [integral_const_mul, ← hConvolution]
      _ = _ := by
        rw [Complex.ofReal_mul, ← integral_complex_ofReal]
        simp only [pc, Complex.ofReal_mul]
  have hDCT {l : Filter ℝ} [l.IsCountablyGenerated] (hz : ∀ᶠ z in l, 0 ≤ z)
      {L : ℂ → ℂ} (hLim : ∀ᵐ ξ : ℂ ∂volume, Tendsto (fun z => G z ξ) l (𝓝 (L ξ))) :
      Tendsto u l (𝓝 (∫ ξ : ℂ, L ξ)) :=
    tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun z => (hGMeas z).aestronglyMeasurable)
      (hz.mono hBoundAE) hMajor hLim
  have hTrace : Tendsto u (𝓝[≥] (0 : ℝ)) (𝓝 (u 0)) := by
    apply hDCT (L := G 0) self_mem_nhdsWithin
    refine ae_of_all _ fun ξ => ?_
    have hCont : Continuous (fun z : ℝ => G z ξ) := by
      unfold G boussinesqInwardSpectrum boussinesqInwardMode
      fun_prop
    exact hCont.continuousAt.continuousWithinAt.tendsto
  have hDecay : Tendsto u atTop (𝓝 0) := by
    have hLim : ∀ᵐ ξ : ℂ ∂volume, Tendsto (fun z => G z ξ) atTop (𝓝 (0 : ℂ)) := by
      filter_upwards [hAway] with ξ hξ
      have hξPos := norm_pos_iff.mpr hξ
      have hk : 0 < 2 * π * ‖ξ‖ := by positivity
      have hMode := (boussinesq_normal_mode lam μ (2 * π * ‖ξ‖) 1 hμ hLamμ hk).2.2.1
      have h := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hMode).const_mul
        ((Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 pc ξ)
      simpa only [G, pc, boussinesqInwardSpectrum, Function.comp_apply, Complex.ofReal_zero, mul_zero] using h
    simpa only [integral_zero] using hDCT (eventually_ge_atTop (0 : ℝ)) hLim
  rw [hAtSurface] at hTrace
  exact ⟨hIntG, hAtSurface, hTrace, hDecay⟩

/-- Absolute convergence, the surface integral law, the right-hand surface trace and
depth decay of the inward displacement superposition for real pressure. -/
theorem boussinesq_inward_superposition_trace {lam μ E ν : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hE : 0 < E)
    (hYoung : E = 2 * μ * (1 + ν)) (hLame : (1 - 2 * ν) * lam = 2 * μ * ν)
    {p : ℂ → ℝ} (hp : Measurable p) (hInt : Integrable p)
    (hFourierInt : Integrable (𝓕 (fun y => Complex.ofReal (p y)))) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ y, |p y| ≤ M) (x : ℂ) :
    let u := boussinesqInwardSuperposition lam μ p x
    let trace := Complex.ofReal ((1 - ν ^ 2) / (π * E) * ∫ y : ℂ, p y * ‖y - x‖⁻¹)
    (∀ z, 0 ≤ z → Integrable (boussinesqInwardSpectrum lam μ p x z)) ∧
      u 0 = trace ∧ Tendsto u (𝓝[≥] (0 : ℝ)) (𝓝 trace) ∧ Tendsto u atTop (𝓝 0) := by
  let pc := fun y : ℂ => Complex.ofReal (p y)
  have hpcInt : Integrable pc := hInt.norm.mono'
    (Complex.continuous_ofReal.measurable.comp hp).aestronglyMeasurable
    (ae_of_all _ fun y => by simp [pc, Complex.norm_real])
  have hHat : Continuous (𝓕 pc) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hpcInt
  have hWeighted := boussinesq_weighted_inverse_radius_integrable hHat.measurable hFourierInt
    (integral_nonneg fun _ => norm_nonneg _) (Real.norm_fourier_le_integral_norm pc)
  exact boussinesq_inward_superposition_trace_of_weighted hμ hLamμ hE hYoung hLame
    hp hInt hWeighted hM hBound x

end Coelestis.Elasticity
