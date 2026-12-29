import CoelestisStatements.Elasticity.BoussinesqNormalMode
import CoelestisStatements.Elasticity.BoussinesqPlanarKernelFourier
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
  sorry

/-- The convolution with inverse radius is absolutely convergent and equals the
inverse Fourier synthesis of the reciprocal-frequency multiplier. -/
theorem boussinesq_inverse_radius_convolution_fourier {p : ℂ → ℂ} (hp : Measurable p)
    (hInt : Integrable p) (hFourierInt : Integrable (𝓕 p)) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ y, ‖p y‖ ≤ M) (x : ℂ) :
    Integrable (fun y : ℂ => p y * Complex.ofReal (‖y - x‖⁻¹)) ∧
    (∫ y : ℂ, p y * Complex.ofReal (‖y - x‖⁻¹)) =
      ∫ ξ : ℂ, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * 𝓕 p ξ * Complex.ofReal (‖ξ‖⁻¹) := by
  sorry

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
  sorry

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
  sorry

end Coelestis.Elasticity
