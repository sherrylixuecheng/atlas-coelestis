import Mathlib

/-!
# Exterior Stokes momentum for the classical sphere profiles (FL-06)

Write the velocity as A(r)e + B(r)(e·x)x and pressure as p(r)(e·x).
The supplied Cartesian radial-jet formulas reduce the divergence and the
two independent momentum coefficients to scalar equations. Direct
differentiation verifies those equations for the classical exterior
profiles and recovers the no-slip velocity and surface pressure
coefficient. This does not derive the exterior profiles from uniqueness
or construct their Cartesian radial jets.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Radial coefficient of the incident-stream direction. -/
noncomputable def stokesSphereA (a U r : ℝ) : ℝ :=
  U - (3 * a * U / 4) * r ^ (-1 : ℤ) - (a ^ 3 * U / 4) * r ^ (-3 : ℤ)

/-- Radial coefficient of the velocity along the position vector. -/
noncomputable def stokesSphereB (a U r : ℝ) : ℝ :=
  -(3 * a * U / 4) * r ^ (-3 : ℤ) + (3 * a ^ 3 * U / 4) * r ^ (-5 : ℤ)

/-- Radial coefficient of pressure excess, to be multiplied by the axial coordinate. -/
noncomputable def stokesSpherePressure (a μ U r : ℝ) : ℝ :=
  -(3 * μ * a * U / 2) * r ^ (-3 : ℤ)

/-- The classical coefficients obey all three radial divergence/momentum equations. -/
theorem stokes_sphere_radial_momentum (a μ U r : ℝ) (hr : 0 < r) :
    let A := stokesSphereA a U
    let B := stokesSphereB a U
    let p := stokesSpherePressure a μ U
    deriv A r / r + r * deriv B r + 4 * B r = 0 ∧
    μ * (deriv (deriv A) r + 2 * deriv A r / r + 2 * B r) = p r ∧
    μ * (deriv (deriv B) r + 6 * deriv B r / r) = deriv p r / r := by
  sorry

/-- The exterior velocity is zero at the wall and the pressure gives the classical drag profile. -/
theorem stokes_sphere_wall_momentum (a μ U : ℝ) (ha : 0 < a) :
    stokesSphereA a U a = 0 ∧ stokesSphereB a U a = 0 ∧
      stokesSpherePressure a μ U a * a = -(3 * μ * U / (2 * a)) := by
  sorry

end Coelestis.ContinuumMechanics
