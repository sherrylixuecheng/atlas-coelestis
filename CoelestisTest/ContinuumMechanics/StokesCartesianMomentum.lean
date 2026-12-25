import Coelestis.ContinuumMechanics.StokesCartesianMomentum

/-!
# Tests for FL-06 · Cartesian momentum of the exterior Stokes sphere solution

**Witness.** Sphere radius `a = 1`, viscosity `μ = 1`, far-field speed `U = 1`, stream direction
`e = (1, 0, 0)` and the exterior point `x = (2, 0, 0)` (radius `2 > a`); the momentum theorem
applies to the `x`-component.

**Known answer.** Combined with the pressure-gradient formula, the viscous term at that point is
`μ Δu_x = ∂ₓ p = 3/8`: the pressure coefficient is `P(r) = −(3/2) r⁻³`, so
`P(2) + P'(2)/2 · (e·x) x₀ = −3/16 + 9/16 = 3/8`, matching the direct derivative of
`−(3/2) x/r³` along the axis.
-/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

private def e0 : Fin 3 → ℝ := ![1, 0, 0]
private def x0 : Fin 3 → ℝ := ![2, 0, 0]

private lemma radius_x0 : stokesCartesianRadius x0 = 2 := by
  rw [stokesCartesianRadius, show ∑ j, x0 j ^ 2 = 2 ^ 2 by simp [x0, Fin.sum_univ_three],
    Real.sqrt_sq (by norm_num)]

private lemma pressure_deriv :
    HasDerivAt (stokesSpherePressure 1 1 1) (9 / 32) 2 := by
  have h := (hasDerivAt_zpow (-3) (2 : ℝ) (Or.inl two_ne_zero)).const_mul (-(3 * 1 * 1 * 1 / 2 : ℝ))
  have hf : stokesSpherePressure 1 1 1 = fun y => -(3 * 1 * 1 * 1 / 2 : ℝ) * y ^ (-3 : ℤ) := rfl
  rw [hf]
  convert h using 1
  norm_num

/-- **Witness and known answer.** At `x = (2, 0, 0)` the Stokes momentum balance gives
`μ Δu_x = 3/8`. -/
example : (1 : ℝ) * (∑ j, stokesPartial (stokesPartial (fun y =>
      stokesCartesianVelocity (stokesSphereA 1 1) (stokesSphereB 1 1) e0 y 0) j) j x0) =
      3 / 8 := by
  rw [stokes_sphere_cartesian_momentum 1 1 1 e0 x0 0 one_pos (by rw [radius_x0]; norm_num),
    stokes_cartesian_pressure_gradient (stokesSpherePressure 1 1 1) e0 x0 0
      (by rw [radius_x0]; norm_num) (by rw [radius_x0]; exact pressure_deriv.differentiableAt),
    radius_x0, pressure_deriv.deriv]
  simp [e0, x0, stokesSpherePressure, Fin.sum_univ_three]
  norm_num

end CoelestisTest.ContinuumMechanics
