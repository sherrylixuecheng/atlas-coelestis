import CoelestisStatements.Spectroscopy.KuboContinuousPathLineShape

/-!
# SP-13 · Kubo's general Gaussian dephasing formula and line shape

**Theory.** Kubo's stochastic line shape for Gaussian frequency modulation (Kubo 1954):
if the transition frequency is `ω₀ + X(t)` with `X` a stationary, centered Gaussian
process of covariance `C`, then the phase factor averages to
`E[exp(i ∫ₛᵗ X)] = exp(-∫₀^{t-s} (t - s - r) C(r) dr)`
(the second cumulant is exact for a Gaussian phase). The dipole correlation is
`exp(iω₀ x) exp(-φ_C(|x|))` with `φ_C(L) = ∫₀ᴸ (L - r) C(r) dr`, and the absorption line
shape is its Fourier transform (Wiener–Khinchin). The exponential covariance
`Δ² e^{-|r|/τ}` of `KuboContinuousPathLineShape` is the special case
`φ_C(L) = Δ²τ²(e^{-L/τ} + L/τ - 1)`.

**Setting.** Probability space `(Ω, P)`; a real process `X ω u` that is a Gaussian
process in Mathlib's sense, centered, with continuous sample paths, and whose covariance
`E[X(u) X(v)] = C(v - u)` depends only on the lag through a continuous function `C`
(wide-sense stationarity). Evenness of `C` is derived, not assumed. The line-shape
theorems also take measurable time slices and a linear lower bound
`γ L - b ≤ φ_C(L)` (`γ > 0`) for the L¹ kernel; this bound is derived from
`C, r C(r) ∈ L¹(0, ∞)` with `∫₀^∞ C > 0` (finite correlation time, nonzero
motional-narrowing width).

**Proof sketch.** Uniform left Riemann sums of `X ω` converge pathwise; each is Gaussian
with variance a double Riemann sum of `C`, which converges to `∫₀ᴸ∫₀ᴸ C(v - u)` by
uniform continuity of `C` on `[-L, L]`. With `P(x) = ∫₀ˣ C` odd (since `C` is even),
the inner integral is `P(L - u) + P(u)`, and integration by parts gives
`∫₀ᴸ P = φ_C(L)`, so the double integral is `2 φ_C(L)`. Dominated convergence of the
characteristic functions finishes the dephasing formula. The rest follows SP-13.2–SP-13.4.

**Not covered.** Non-Gaussian modulation (higher cumulants), quantum detailed balance,
a model-free Wiener–Khinchin theorem, and the Hamiltonian derivation of SP-20's
first-order amplitude equation. Continuity of `C` is kept as a hypothesis (it is implied
by continuous paths for a Gaussian process, but that is not proved here).

Catalogue: SP-13 (parent), SP-13.7–SP-13.9; builds on SP-13.1–SP-13.4, SP-20, SP-23.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform

namespace Coelestis.Spectroscopy

/-- Kubo's Gaussian phase exponent `φ_C(L) = ∫₀ᴸ (L - r) C(r) dr` of a covariance `C`. -/
noncomputable def kuboGaussianPhaseExponent (C : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..L, (L - r) * C r

/-- Kubo dipole covariance kernel `exp(iω₀ x) exp(-φ_C(|x|))` for covariance `C`. -/
noncomputable def kuboGaussianCovarianceKernel (ω₀ : ℝ) (C : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(ω₀ * x) : ℂ)) *
    (Real.exp (-kuboGaussianPhaseExponent C |x|) : ℂ)

/-- **Kubo's general Gaussian dephasing formula.** For a centered Gaussian frequency
process with continuous sample paths and stationary continuous covariance `C`,
`E[exp(i∫ₛᵗ X)] = exp(-∫₀^{t-s} (t - s - r) C(r) dr)`. The Gaussian law of the phase,
its quadrature and the evenness of `C` are derived, not assumed. -/
theorem kubo_gaussian_increment_dephasing
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω))
    (C : ℝ → ℝ) (hC : Continuous C)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u))
    {s t : ℝ} (hst : s ≤ t) :
    (∫ ω, Complex.exp (Complex.I * ((∫ u in s..t, X ω u : ℝ) : ℂ)) ∂P) =
      (Real.exp (-kuboGaussianPhaseExponent C (t - s)) : ℂ) := by
  sorry

/-- Two-time correlation of the phase-modulated dipole for a continuous Gaussian frequency
process with stationary continuous covariance `C`: the Kubo kernel at the lag `t - s`. -/
theorem kubo_gaussian_phase_dipole_correlation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ : ℝ) (C : ℝ → ℝ) (hC : Continuous C)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u))
    (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
      kuboGaussianCovarianceKernel ω₀ C (t - s) := by
  sorry

/-- The Kubo kernel is integrable when the phase exponent grows at least linearly. -/
theorem kubo_gaussian_covariance_kernel_integrable (ω₀ : ℝ) (C : ℝ → ℝ) (hC : Continuous C)
    {γ b : ℝ} (hγ : 0 < γ)
    (hGrowth : ∀ L, 0 ≤ L → γ * L - b ≤ kuboGaussianPhaseExponent C L) :
    Integrable (kuboGaussianCovarianceKernel ω₀ C) := by
  sorry

/-- Finite correlation time gives linear growth of Kubo's exponent: if `C` and `r C(r)`
are integrable on `(0, ∞)` and `∫₀^∞ C > 0`, then `γ L - b ≤ φ_C(L)` for some `γ > 0`. -/
theorem kubo_gaussian_phase_exponent_linear_growth (C : ℝ → ℝ) (hC : Continuous C)
    (hInt : IntegrableOn C (Ioi 0)) (hMom : IntegrableOn (fun r => r * C r) (Ioi 0))
    (hPos : 0 < ∫ r in Ioi (0 : ℝ), C r) :
    ∃ γ b : ℝ, 0 < γ ∧ ∀ L, 0 ≤ L → γ * L - b ≤ kuboGaussianPhaseExponent C L := by
  sorry

/-- **Kubo/Wiener–Khinchin line shape for general Gaussian modulation.** The normalized
expected periodogram of the phase-modulated dipole converges to the Fourier transform of
the Kubo kernel `exp(iω₀ x) exp(-φ_C(|x|))`, which is real and nonnegative. -/
theorem kubo_gaussian_line_shape_and_spectrum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ) (C : ℝ → ℝ) (hC : Continuous C)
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

/-- Weak-drive absorption rate for general Gaussian modulation: for the first-order
rotating-wave amplitude equation with zero initial amplitude, the mean transition
probability per unit time converges to `|g|²` times the Fourier transform of the Kubo
kernel. -/
theorem kubo_gaussian_weak_drive_absorption
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ) (C : ℝ → ℝ) (hC : Continuous C)
    {γ b : ℝ} (hγ : 0 < γ)
    (hGrowth : ∀ L, 0 ≤ L → γ * L - b ≤ kuboGaussianPhaseExponent C L)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = C (v - u))
    (a : Ω → ℝ → ℂ) (g : ℂ) (hInitial : ∀ ω, a ω 0 = 0)
    (hDrive : ∀ ω t, HasDerivAt (a ω)
      (g * demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t) t) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖a ω ((n : ℝ) + 1)‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 ((↑(‖g‖ ^ 2) : ℂ) * 𝓕 (kuboGaussianCovarianceKernel ω₀ C) ν)) := by
  sorry

/-- The exponential covariance `Δ² e^{-|r|/τ}` gives Kubo's exponent
`Δ²τ²(e^{-L/τ} + L/τ - 1)`, so the general kernel reduces to `kuboCovarianceKernel`. -/
theorem kuboGaussianPhaseExponent_exponential (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {L : ℝ} (hL : 0 ≤ L) :
    kuboGaussianPhaseExponent (fun r => Δ ^ 2 * Real.exp (-|r| / τ)) L =
      Δ ^ 2 * τ ^ 2 * (Real.exp (-L / τ) + L / τ - 1) := by
  sorry

/-- For the exponential covariance the general Kubo kernel is `kuboCovarianceKernel`. -/
theorem kuboGaussianCovarianceKernel_exponential (ω₀ Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    kuboGaussianCovarianceKernel ω₀ (fun r => Δ ^ 2 * Real.exp (-|r| / τ)) =
      kuboCovarianceKernel ω₀ Δ τ := by
  sorry

/-- The exponential covariance satisfies the linear-growth hypothesis with
`γ = Δ²τ`, `b = Δ²τ²`. -/
theorem kubo_exponential_phase_exponent_growth (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) (L : ℝ)
    (hL : 0 ≤ L) :
    Δ ^ 2 * τ * L - Δ ^ 2 * τ ^ 2 ≤
      kuboGaussianPhaseExponent (fun r => Δ ^ 2 * Real.exp (-|r| / τ)) L := by
  sorry

end Coelestis.Spectroscopy
