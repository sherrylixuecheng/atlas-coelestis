import CoelestisStatements.Spectroscopy.RectangularLagReduction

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
  sorry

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
  sorry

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
  sorry

end Coelestis.Spectroscopy
