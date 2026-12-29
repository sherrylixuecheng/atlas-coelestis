import CoelestisStatements.Spectroscopy.KuboModulationLimits
import CoelestisStatements.Spectroscopy.KuboRelaxationLineShape

/-!
# SP-13 · Laboratory-frequency Kubo line shape

The two-sided Fourier transform of the exponential-Gaussian Kubo covariance is
the spectrum used by the continuous-path periodogram limit. For positive modulation
amplitude Δ and correlation time τ, change variables from laboratory lag t to
dimensionless lag s = σ t. The Fourier argument is in cycles per unit time, so a
dimensionless angular detuning x corresponds to (ω₀ + σ x) / (2π). The Jacobian
gives a factor σ in the normalized spectrum. Hermitian symmetry replaces the
two-sided integral with twice the real part of the positive-time response.

For slow modulation the scale σ is Δ. For fast modulation the scale σ is Δ²τ,
so unit dimensionless Lorentzian half-width corresponds to Δ²τ in angular
laboratory frequency. The two limits concern the spectrum of the supplied Kubo
model. Microscopic derivation of Gaussian frequency modulation and of the
weak-drive dipole model is outside the scope.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped FourierTransform Topology ComplexConjugate

namespace Coelestis.Spectroscopy

/-- The laboratory spectrum with the slow-modulation frequency scale Δ. -/
theorem kubo_laboratory_spectrum_slow_scale
    (ω₀ x : ℝ) {Δ τ : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ) :
    Δ • 𝓕 (kuboCovarianceKernel ω₀ Δ τ) ((ω₀ + Δ * x) / (2 * Real.pi)) =
      (2 : ℂ) * ↑(kuboResponse (kuboSlowPhase (Δ * τ)) x).re := by
  sorry

/-- The laboratory spectrum with the motional-narrowing scale Δ²τ. -/
theorem kubo_laboratory_spectrum_fast_scale
    (ω₀ x : ℝ) {Δ τ : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ) :
    (Δ ^ 2 * τ) • 𝓕 (kuboCovarianceKernel ω₀ Δ τ)
        ((ω₀ + (Δ ^ 2 * τ) * x) / (2 * Real.pi)) =
      (2 : ℂ) * ↑(kuboResponse (kuboFastPhase ((Δ * τ) ^ 2)) x).re := by
  sorry

/-- At fixed detuning in units of Δ, the normalized laboratory spectrum tends to a Gaussian. -/
theorem kubo_laboratory_spectrum_gaussian
    {Δ τ : ℕ → ℝ} (hΔ : ∀ n, 0 < Δ n) (hτ : ∀ n, 0 < τ n)
    (ha : ∀ n, 1 ≤ Δ n * τ n) (hlim : Tendsto (fun n => Δ n * τ n) atTop atTop)
    (ω₀ x : ℝ) :
    Tendsto (fun n => Δ n • 𝓕 (kuboCovarianceKernel ω₀ (Δ n) (τ n))
        ((ω₀ + Δ n * x) / (2 * Real.pi))) atTop
      (𝓝 ((2 * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2))) := by
  sorry

/-- At fixed detuning in units of Δ²τ, the normalized laboratory spectrum tends to a
Lorentzian with unit angular half-width. -/
theorem kubo_laboratory_spectrum_lorentzian
    {Δ τ : ℕ → ℝ} (hΔ : ∀ n, 0 < Δ n) (hτ : ∀ n, 0 < τ n)
    (hb : ∀ n, (Δ n * τ n) ^ 2 ≤ 1)
    (hlim : Tendsto (fun n => (Δ n * τ n) ^ 2) atTop (𝓝 0))
    (ω₀ x : ℝ) :
    Tendsto (fun n => (Δ n ^ 2 * τ n) • 𝓕 (kuboCovarianceKernel ω₀ (Δ n) (τ n))
        ((ω₀ + (Δ n ^ 2 * τ n) * x) / (2 * Real.pi))) atTop
      (𝓝 ((2 : ℂ) * ↑(1 / (1 + x ^ 2) : ℝ))) := by
  sorry

end Coelestis.Spectroscopy
