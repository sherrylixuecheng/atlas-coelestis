import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# SP-17 · Continuum autocorrelation and stochastic line-shape kernel

The energy-spectrum identity concerns a deterministic integrable complex signal, with
Fourier convention exp(-2πiνt). Its autocorrelation is convolution with the reflected
conjugate. For a Hermitian lag correlation the two-sided transform folds into
twice the real part of its positive-time spectrum. The separate Kubo result evaluates the half-variance in the Gaussian
dephasing model when the frequency covariance decays exponentially. The stationarity
limit of expected periodograms, the Gaussian characteristic function and the optical
linear-response derivation are outside these statements.

The proofs use the convolution theorem, reflection invariance of Lebesgue measure,
and an antiderivative of the exponentially decaying covariance weighted by the lag.
-/

namespace Coelestis.Spectroscopy

open Complex MeasureTheory
open scoped ComplexConjugate FourierTransform

/-- Whole-line autocorrelation of a complex dipole signal at lag `t`. -/
noncomputable def dipoleAutocorrelation (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, f s * star (f (s - t))

/-- The Fourier transform of the autocorrelation is the (nonnegative) squared Fourier
magnitude of an integrable deterministic signal. -/
theorem fourier_dipoleAutocorrelation {f : ℝ → ℂ} (hf : Integrable f) (ν : ℝ) :
    𝓕 (dipoleAutocorrelation f) ν = (↑(‖𝓕 f ν‖ ^ 2) : ℂ) := by
  sorry

/-- For an integrable Hermitian lag correlation, the two-sided Fourier line shape is
twice the real part of its positive-time Fourier integral. -/
theorem fourier_hermitianCorrelation {C : ℝ → ℂ} (hC : Integrable C)
    (hHerm : ∀ t, C (-t) = conj (C t)) (ν : ℝ) :
    𝓕 C ν = (2 : ℂ) * ↑(∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * t * ν) * I) * C t).re := by
  sorry

/-- Half of the accumulated phase variance from an exponential frequency covariance
`Δ² exp(-s/τ)` at nonnegative lags, for observation time `t ≥ 0`. -/
theorem exponentialCovariance_phaseHalfVariance (Δ : ℝ) {τ t : ℝ}
    (hτ : 0 < τ) (ht : 0 ≤ t) :
    (∫ s in 0..t, (t - s) * (Δ ^ 2 * Real.exp (-s / τ))) =
      Δ ^ 2 * τ ^ 2 * (Real.exp (-t / τ) + t / τ - 1) := by
  sorry

end Coelestis.Spectroscopy
