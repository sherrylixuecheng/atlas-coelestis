import CoelestisStatements.Spectroscopy.KuboGaussianCovarianceLineShape

/-!
# SP-13 · Continuity of a Gaussian stationary covariance from continuous paths

**Theory.** For a centered Gaussian process `X` with continuous sample paths and
stationary covariance `E[X(u) X(v)] = C(v - u)`, the covariance function `C` is
continuous. Hence Kubo's Gaussian dephasing formula
`E[exp(i ∫ₛᵗ X)] = exp(-∫₀^{t-s} (t - s - r) C(r) dr)` (`kubo_gaussian_increment_dephasing`) and its line-shape
consequences hold without assuming continuity of `C`.

**Setting.** Probability space `(Ω, P)`; `X ω u` a real Gaussian process in Mathlib's
sense, centered, with continuous paths, covariance a function of the lag. No continuity,
evenness or boundedness of `C` is assumed.

**Proof sketch.** Fix `h`. For each `x`, `W_x = X(0) + X(x)` is a centered Gaussian
variable (a sum of two coordinates of a Gaussian process) with variance `2C(0) + 2C(x)`,
so `E exp(iW_x) = exp(-(C(0) + C(x)))`. As `x → h`, `W_x → W_h` pointwise by path
continuity, and `|exp(iW_x)| = 1`, so dominated convergence gives convergence of the
characteristic values. Taking real parts and the logarithm gives `C(x) → C(h)`. (This is
the mechanism by which almost-sure convergence of Gaussian variables forces convergence
of their second moments; only the characteristic function at `1` is needed.)

**Not covered.** Non-Gaussian processes (continuity of paths alone does not give
continuity of the covariance without uniform integrability); noncentered processes.

Catalogue: SP-13 (parent), SP-13.12–SP-13.14; removes the hypothesis `hC` of
`kubo_gaussian_increment_dephasing`, SP-13.7 and SP-13.8.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform

namespace Coelestis.Spectroscopy

/-- **Continuity of the covariance of a continuous stationary Gaussian process.** For a
centered Gaussian process with continuous sample paths whose covariance depends only on
the lag, `E[X(u) X(v)] = C(v - u)`, the function `C` is continuous. -/
theorem gaussian_stationary_covariance_continuous
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (C : ℝ → ℝ)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u)) :
    Continuous C := by
  sorry

/-- **Kubo's Gaussian dephasing formula without a continuity hypothesis on `C`.** For a
centered Gaussian frequency process with continuous paths and stationary covariance `C`,
`E[exp(i∫ₛᵗ X)] = exp(-∫₀^{t-s} (t - s - r) C(r) dr)`. -/
theorem kubo_gaussian_increment_dephasing_of_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (C : ℝ → ℝ)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u))
    {s t : ℝ} (hst : s ≤ t) :
    (∫ ω, Complex.exp (Complex.I * ((∫ u in s..t, X ω u : ℝ) : ℂ)) ∂P) =
      (Real.exp (-kuboGaussianPhaseExponent C (t - s)) : ℂ) := by
  sorry

/-- Two-time correlation of the phase-modulated dipole, without a continuity hypothesis
on `C`: the general Kubo kernel at the lag `t - s`. -/
theorem kubo_gaussian_phase_dipole_correlation_of_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ : ℝ) (C : ℝ → ℝ)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u))
    (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
      kuboGaussianCovarianceKernel ω₀ C (t - s) := by
  sorry

/-- Kubo line shape for general Gaussian modulation without a continuity hypothesis on
`C`: the periodogram limit is the Fourier transform of the general Kubo kernel, which is
real and nonnegative. -/
theorem kubo_gaussian_line_shape_and_spectrum_of_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ) (C : ℝ → ℝ)
    {γ b : ℝ} (hγ : 0 < γ)
    (hGrowth : ∀ L, 0 ≤ L → γ * L - b ≤ kuboGaussianPhaseExponent C L)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν)) ∧
      (𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν).im = 0 ∧
      0 ≤ (𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν).re := by
  sorry

end Coelestis.Spectroscopy
