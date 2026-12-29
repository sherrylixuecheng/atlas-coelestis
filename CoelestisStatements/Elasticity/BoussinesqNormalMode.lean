import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# EA-22 · The normal compliance of an isotropic elastic half-space

The homogeneous solid occupies depth `z ≥ 0`, with outward normal `-e_z`. Rotate a nonzero
horizontal wavevector to the first axis and use real quadratures `U(z) sin(k x)` and
`W(z) cos(k x)` for the longitudinal and inward displacements. With no transverse
component or body force, the static Navier–Lamé equations give the two modal equations
below. In particular the divergence amplitude is `k U + W'`. The shear and normal stress
amplitudes at the surface are `μ(U' - k W)` and `λ k U + (λ + 2μ)W'`. Thus a positive
inward normal traction amplitude `P` requires the normal stress amplitude `-P`.

The decaying affine-times-exponential solution yields
`W(0) = P (λ + 2μ)/(2μ k (λ + μ))`. In Young's modulus and Poisson's ratio this is
`2 (1 - ν²) P/(E k)`. The physical bulk stability assumptions imply the two positivity
conditions used here. Fourier superposition and the zero horizontal mode require their own
treatment.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set Filter Topology

namespace Coelestis.Elasticity

/-- The Fourier-mode Navier–Lamé equations and the normal-load boundary conditions.
Here `k` is angular wavenumber and `P` is the amplitude of inward surface traction. -/
noncomputable def boussinesqNormalModeSolves (lam μ k P : ℝ) (U W : ℝ → ℝ) : Prop :=
  (∀ z : ℝ, 0 ≤ z →
    μ * (deriv (deriv U) z - k ^ 2 * U z) -
      (lam + μ) * k * (k * U z + deriv W z) = 0 ∧
    μ * (deriv (deriv W) z - k ^ 2 * W z) +
      (lam + μ) * (k * deriv U z + deriv (deriv W) z) = 0) ∧
  μ * (deriv U 0 - k * W 0) = 0 ∧
  lam * k * U 0 + (lam + 2 * μ) * deriv W 0 = -P

/-- Longitudinal sine-quadrature displacement for the normal traction mode. -/
noncomputable def boussinesqLongitudinalMode (lam μ k P z : ℝ) : ℝ :=
  (-(P / (2 * k * (lam + μ))) + P / (2 * μ) * z) * exp (-k * z)

/-- Inward normal cosine-quadrature displacement for the normal traction mode. -/
noncomputable def boussinesqInwardMode (lam μ k P z : ℝ) : ℝ :=
  (P * (lam + 2 * μ) / (2 * μ * k * (lam + μ)) + P / (2 * μ) * z) * exp (-k * z)

/-- The explicit inward load mode satisfies the static equations and both traction conditions,
decays into the solid, and has the stated surface compliance. -/
theorem boussinesq_normal_mode (lam μ k P : ℝ)
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hk : 0 < k) :
    boussinesqNormalModeSolves lam μ k P
      (boussinesqLongitudinalMode lam μ k P) (boussinesqInwardMode lam μ k P) ∧
    Tendsto (boussinesqLongitudinalMode lam μ k P) atTop (𝓝 0) ∧
    Tendsto (boussinesqInwardMode lam μ k P) atTop (𝓝 0) ∧
    boussinesqInwardMode lam μ k P 0 = P * (lam + 2 * μ) / (2 * μ * k * (lam + μ)) := by
  sorry

/-- The inward compliance in Young's modulus and Poisson's ratio, with the angular-wavenumber
convention. The elastic constants are tied by the isotropic Hooke relations. -/
theorem boussinesq_normal_mode_young {lam μ E ν k P : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hE : 0 < E) (hk : 0 < k)
    (hYoung : E = 2 * μ * (1 + ν)) (hLame : (1 - 2 * ν) * lam = 2 * μ * ν) :
    boussinesqInwardMode lam μ k P 0 = 2 * (1 - ν ^ 2) * P / (E * k) := by
  sorry

/-- The explicit mode is unique on the closed half-space among twice continuously
differentiable depth profiles whose displacements and first derivatives decay. -/
theorem boussinesq_normal_mode_unique {lam μ k P : ℝ} {U W : ℝ → ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hk : 0 < k)
    (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W)
    (hSol : boussinesqNormalModeSolves lam μ k P U W)
    (hUDecay : Tendsto U atTop (𝓝 0)) (hWDecay : Tendsto W atTop (𝓝 0))
    (hUDerivDecay : Tendsto (deriv U) atTop (𝓝 0))
    (hWDerivDecay : Tendsto (deriv W) atTop (𝓝 0)) :
    ∀ z : ℝ, 0 ≤ z →
      U z = boussinesqLongitudinalMode lam μ k P z ∧
      W z = boussinesqInwardMode lam μ k P z := by
  sorry

end Coelestis.Elasticity
