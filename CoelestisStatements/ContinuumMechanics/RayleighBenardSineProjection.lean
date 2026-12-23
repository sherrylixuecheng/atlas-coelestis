import Mathlib

/-!
# FL-20 · Vertical projection onto the free-free sine modes

A twice differentiable Dirichlet profile has its second derivative
project to −(nπ)² times its sine coefficient. The boundary term
vanishes at both plates by differentiating the Wronskian.
The result lets one project a general stationary separated Boussinesq
profile, including the profile of its vertical Helmholtz operator
when the free-free conditions hold. Completeness and the horizontal
Fourier reduction are separate.
-/

set_option autoImplicit false
open MeasureTheory Set intervalIntegral

namespace Coelestis.ContinuumMechanics

noncomputable def rayleighSineCoefficient (n : ℕ) (u : ℝ → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, u z * Real.sin (n * Real.pi * z)

theorem rayleigh_sine_project_second_derivative (n : ℕ) (u u' u'' : ℝ → ℝ)
    (hU : ∀ z, HasDerivAt u (u' z) z) (hU' : ∀ z, HasDerivAt u' (u'' z) z)
    (hU'' : Continuous u'') (h₀ : u 0 = 0) (h₁ : u 1 = 0) :
    rayleighSineCoefficient n u'' = -(n * Real.pi) ^ 2 * rayleighSineCoefficient n u := by
  sorry

end Coelestis.ContinuumMechanics
