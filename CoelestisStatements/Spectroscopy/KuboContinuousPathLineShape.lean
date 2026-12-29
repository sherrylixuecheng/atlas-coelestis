import CoelestisStatements.Spectroscopy.KuboParentAssembly

/-!
# SP-13 · Kubo line shape from a continuous Gaussian frequency process

**Theory.** Kubo's stochastic line shape (Kubo 1954): a transition frequency
`ω₀ + X(t)` modulated by a stationary centered Gaussian process with covariance
`Δ² exp(-|t - s|/τ)` gives the dipole correlation
`⟨μ(t) μ(s)*⟩ = exp(iω₀(t - s)) exp(-Δ²τ²(e^{-|t-s|/τ} + |t-s|/τ - 1))`,
and by Wiener–Khinchin the absorption line shape is its Fourier transform.

**Setting.** Probability space `(Ω, P)`, a real process `X ω u` that is a Gaussian
process in Mathlib's sense, centered, with the exponential covariance above
(`τ > 0`), whose sample paths `u ↦ X ω u` are continuous and whose time slices
`ω ↦ X ω u` are measurable. The dipole is the unit-amplitude phase-modulated trace
`kuboPhaseDipole X ω₀`.

**What this removes.** The parent assembly `KuboParentAssembly` reaches the same
conclusions only under
* `hQuad`: a dominated almost-sure quadrature of every translated phase integral,
  with an `L²` envelope;
* `hFirst`, `hPair`: joint integrability of the process and of its products on
  every translated observation window;
* `hPath`: pathwise interval integrability;
* `hMeas`, `hBound`: measurability and an essential bound of the demodulated
  finite-window kernel.
Here all of them follow from continuity of sample paths and measurability of
time slices. The phase increment `∫_s^t X` is the pointwise limit of uniform
Riemann sums; each sum is Gaussian with variance equal to a double Riemann sum
of the covariance, which converges to the square integral because the
exponential covariance is Lipschitz. Dominated convergence of the characteristic
functions then gives the exact Kubo factor without assuming a Gaussian phase.
The kernel has modulus one and is jointly measurable (Carathéodory), which gives
the finite-window integrability.

**Not covered.** Existence of such a process (e.g. a continuous
Ornstein–Uhlenbeck modification) is not constructed; `Δ ≠ 0` is needed for the
`L¹` covariance (for `Δ = 0` the line is a delta function). Quantum detailed
balance and the derivation of the first-order amplitude equation from a
Hamiltonian are outside this version.

Catalogue: SP-13 (parent), building on SP-20, SP-21, SP-22, SP-23.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform

namespace Coelestis.Spectroscopy

/-- Kubo's dephasing factor for the phase increment of a centered Gaussian frequency
process with exponential covariance and continuous sample paths. The Gaussian law of
the increment, its quadrature and its integrability are derived, not assumed. -/
theorem kubo_continuous_increment_dephasing
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω))
    (Δ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    {s t : ℝ} (hst : s ≤ t) :
    (∫ ω, Complex.exp (Complex.I * ((∫ u in s..t, X ω u : ℝ) : ℂ)) ∂P) =
      (Real.exp (-(Δ ^ 2 * τ ^ 2 * (Real.exp (-(t - s) / τ) + (t - s) / τ - 1))) : ℂ) := by
  sorry

/-- Two-time correlation of the phase-modulated dipole for a continuous Gaussian
frequency process: the stationary Kubo covariance kernel at the lag `t - s`. -/
theorem kubo_phase_dipole_correlation_of_continuous
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ Δ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
      kuboCovarianceKernel ω₀ Δ τ (t - s) := by
  sorry

/-- The finite-window demodulated kernel of the phase-modulated dipole is integrable,
from continuity of sample paths and measurability of time slices. -/
theorem kubo_phase_dipole_kernel_integrable_of_continuous
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (n : ℕ) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))) := by
  sorry

/-- Kubo/Wiener–Khinchin line shape for a continuous Gaussian frequency process: the
normalized expected periodogram of the phase-modulated dipole converges to the Fourier
transform of the Kubo covariance kernel, which is real and nonnegative. -/
theorem kubo_line_shape_and_spectrum_of_continuous_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ) (hΔ : Δ ≠ 0) (hτ : 0 < τ)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) ∧
      (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν).im = 0 ∧
      0 ≤ (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν).re := by
  sorry

/-- Weak-drive absorption rate of the Kubo phase-modulated dipole: for the first-order
rotating-wave amplitude equation with zero initial amplitude, the mean transition
probability per unit time converges to the squared coupling times the Fourier transform
of the Kubo covariance kernel. -/
theorem kubo_weak_drive_absorption_of_continuous_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ) (hΔ : Δ ≠ 0) (hτ : 0 < τ)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    (a : Ω → ℝ → ℂ) (g : ℂ) (hInitial : ∀ ω, a ω 0 = 0)
    (hDrive : ∀ ω t, HasDerivAt (a ω)
      (g * demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t) t) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖a ω ((n : ℝ) + 1)‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 ((↑(‖g‖ ^ 2) : ℂ) * 𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) := by
  sorry

end Coelestis.Spectroscopy
