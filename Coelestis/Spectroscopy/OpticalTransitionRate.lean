import Coelestis.Spectroscopy.RectangularLagReduction

/-!
# SP-13 · Weak-drive optical transition rate

In the rotating-wave first-order amplitude equation, the dipole trace can
fluctuate from shot to shot. Integrating the initial-value equation gives
the frequency-demodulated dipole integral. The ensemble mean of its squared
modulus per unit time converges to the autocorrelation spectrum. This is
weak-drive spectroscopy at the level of first-order transition probability,
with the drive and inverse Planck constant absorbed into the coupling.
Saturation and quantum detailed balance are outside this model.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped FourierTransform ComplexConjugate Topology

namespace Coelestis.Spectroscopy

/-- The first-order optical amplitude is the demodulated dipole integral,
including the complex drive factor. -/
theorem weak_drive_amplitude_from_ode {Ω : Type*} (D a : Ω → ℝ → ℂ)
    (ν : ℝ) (g : ℂ) (hD : ∀ ω, Continuous (D ω))
    (hInitial : ∀ ω, a ω 0 = 0)
    (hDrive : ∀ ω t, HasDerivAt (a ω) (g * demodulatedDipole D ν ω t) t)
    (ω : Ω) {T : ℝ} (hT : 0 ≤ T) :
    a ω T = g * ∫ t in Icc 0 T, demodulatedDipole D ν ω t := by
  have hCont : Continuous (demodulatedDipole D ν ω) := by
    unfold demodulatedDipole dipolePeriodogramPhase
    exact (by fun_prop : Continuous (fun t : ℝ =>
      Complex.exp (↑(-2 * Real.pi * t * ν) * I))).mul (hD ω)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hDrive ω t) ((continuous_const.mul hCont).intervalIntegrable (a := 0) (b := T))
  rw [hInitial, sub_zero, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc, integral_const_mul] at hFTC
  exact hFTC.symm

/-- For a stationary dipole and continuous sample paths, the long-window
weak-drive absorption rate equals the Fourier spectrum times the squared
drive factor. -/
theorem weak_drive_absorption_rate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D a : Ω → ℝ → ℂ) (C : ℝ → ℂ)
    (ν : ℝ) (g : ℂ) (hD : ∀ ω, Continuous (D ω)) (hC : Integrable C)
    (hInitial : ∀ ω, a ω 0 = 0)
    (hDrive : ∀ ω t, HasDerivAt (a ω) (g * demodulatedDipole D ν ω t) t)
    (hJoint : ∀ n : ℕ, Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖a ω ((n : ℝ) + 1)‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 ((↑(‖g‖ ^ 2) : ℂ) * 𝓕 C ν)) := by
  have hRate := (stationary_expected_periodogram_limit P D C ν hC hJoint hStationary)
  have hScaled := hRate.const_mul ((↑(‖g‖ ^ 2) : ℂ))
  refine hScaled.congr (fun n => ?_)
  have hPoint (ω : Ω) :
      (↑(‖a ω ((n : ℝ) + 1)‖ ^ 2) : ℂ) = (↑(‖g‖ ^ 2) : ℂ) *
        (↑(‖∫ t in Icc 0 ((n : ℝ) + 1), demodulatedDipole D ν ω t‖ ^ 2) : ℂ) := by
    rw [weak_drive_amplitude_from_ode D a ν g hD hInitial hDrive ω (by positivity),
      norm_mul, mul_pow, Complex.ofReal_mul]
  simp_rw [hPoint, integral_const_mul, Complex.real_smul]
  ring

/-- The Wiener–Khinchin spectrum of an integrable stationary covariance
is real and nonnegative, by taking the limit of nonnegative periodograms. -/
theorem stationary_dipole_spectrum_nonnegative {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → ℝ → ℂ) (C : ℝ → ℂ)
    (ν : ℝ) (hC : Integrable C)
    (hJoint : ∀ n : ℕ, Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    (𝓕 C ν).im = 0 ∧ 0 ≤ (𝓕 C ν).re := by
  let rate (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹ *
    ∫ ω, ‖∫ t in Icc 0 ((n : ℝ) + 1), demodulatedDipole D ν ω t‖ ^ 2 ∂P
  have hLim : Tendsto (fun n => (rate n : ℂ)) atTop (𝓝 (𝓕 C ν)) := by
    simpa only [rate, Complex.ofReal_mul, integral_complex_ofReal, Complex.real_smul] using
      stationary_expected_periodogram_limit P D C ν hC hJoint hStationary
  have hIm : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 ((𝓕 C ν).im)) := by
    simpa only [Function.comp_def, Complex.ofReal_im] using
      Complex.continuous_im.continuousAt.tendsto.comp hLim
  have hRe : Tendsto rate atTop (𝓝 ((𝓕 C ν).re)) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hLim
  refine ⟨tendsto_nhds_unique hIm tendsto_const_nhds, ge_of_tendsto hRe ?_⟩
  refine Eventually.of_forall fun n => mul_nonneg (by positivity) ?_
  exact integral_nonneg fun ω => sq_nonneg _

end Coelestis.Spectroscopy
