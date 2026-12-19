import CoelestisStatements.ContinuumMechanics.StokesCartesianDivergence

/-!
# FL-06 · Cartesian momentum of the exterior Stokes sphere solution

The Cartesian pressure gradient and velocity Laplacian are obtained by
differentiating in each coordinate. Away from the origin these reduce to
the two radial momentum coefficients already verified for the sphere
profiles. Together with the Cartesian divergence result, this verifies
the stationary Stokes equations. Exterior-domain uniqueness is separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Filter
open scoped Topology BigOperators

/-- Coordinate derivative along the line obtained by varying one coordinate. -/
noncomputable def stokesPartial (f : (Fin 3 → ℝ) → ℝ) (j : Fin 3)
    (x : Fin 3 → ℝ) : ℝ := deriv (fun t => f (Function.update x j t)) (x j)

private theorem stokes_radius_coordinate (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ)
    (hr : 0 < stokesCartesianRadius (Function.update x j t)) :
    HasDerivAt (fun y => stokesCartesianRadius (Function.update x j y))
      (t / stokesCartesianRadius (Function.update x j t)) t := by
  sorry

private theorem stokes_axis_coordinate (e x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun y => ∑ k, e k * Function.update x j y k) (e j) t := by
  sorry

private theorem stokes_position_coordinate (x : Fin 3 → ℝ) (j i : Fin 3) (t : ℝ) :
    HasDerivAt (fun y => Function.update x j y i) (if i = j then 1 else 0) t := by
  sorry

/-- Exact Cartesian pressure gradient for a radial pressure coefficient. -/
theorem stokes_cartesian_pressure_gradient (p : ℝ → ℝ) (e x : Fin 3 → ℝ) (i : Fin 3)
    (hr : 0 < stokesCartesianRadius x) (hp : DifferentiableAt ℝ p (stokesCartesianRadius x)) :
    stokesPartial (fun y => p (stokesCartesianRadius y) * (∑ j, e j * y j)) i x =
      p (stokesCartesianRadius x) * e i +
        deriv p (stokesCartesianRadius x) / stokesCartesianRadius x *
          (∑ j, e j * x j) * x i := by
  sorry

/-- The Cartesian Laplacian reduces to the two standard radial coefficients. -/
theorem stokes_cartesian_velocity_laplacian (A B : ℝ → ℝ) (e x : Fin 3 → ℝ) (i : Fin 3)
    (hr : 0 < stokesCartesianRadius x)
    (hA : ∀ r, 0 < r → ContDiffAt ℝ 2 A r) (hB : ∀ r, 0 < r → ContDiffAt ℝ 2 B r) :
    (∑ j, stokesPartial (stokesPartial (fun y => stokesCartesianVelocity A B e y i) j) j x) =
      (deriv (deriv A) (stokesCartesianRadius x) +
        2 * deriv A (stokesCartesianRadius x) / stokesCartesianRadius x +
        2 * B (stokesCartesianRadius x)) * e i +
      (deriv (deriv B) (stokesCartesianRadius x) +
        6 * deriv B (stokesCartesianRadius x) / stokesCartesianRadius x) *
        (∑ j, e j * x j) * x i := by
  sorry

/-- The classical exterior profiles solve the Cartesian stationary momentum
equation componentwise at every point of the exterior domain. -/
theorem stokes_sphere_cartesian_momentum (a μ U : ℝ) (e x : Fin 3 → ℝ)
    (i : Fin 3) (ha : 0 < a) (hx : a ≤ stokesCartesianRadius x) :
    μ * (∑ j, stokesPartial (stokesPartial (fun y =>
      stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e y i) j) j x) =
      stokesPartial (fun y => stokesSpherePressure a μ U (stokesCartesianRadius y) *
        (∑ j, e j * y j)) i x := by
  sorry

end Coelestis.ContinuumMechanics
