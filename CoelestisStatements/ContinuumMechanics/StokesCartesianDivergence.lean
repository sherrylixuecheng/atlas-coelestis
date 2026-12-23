import CoelestisStatements.ContinuumMechanics.StokesSphereMomentum
import Mathlib

/-!
# FL-06 · Cartesian incompressibility of the Stokes sphere field

The Cartesian ansatz is uᵢ = A(r)eᵢ + B(r)(e⋅x)xᵢ. Differentiate
each component in its coordinate direction using the Euclidean radius
and sum. This gives the radial divergence expression and, with the
existing sphere profiles, zero divergence away from the origin.
Cartesian momentum and exterior-domain uniqueness are separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.ContinuumMechanics

noncomputable def stokesCartesianRadius (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ j, (x j) ^ 2)

noncomputable def stokesCartesianVelocity (A B : ℝ → ℝ) (e x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  A (stokesCartesianRadius x) * e i +
    B (stokesCartesianRadius x) * (∑ j, e j * x j) * x i

theorem stokes_cartesian_divergence_formula (A B : ℝ → ℝ) (e x : Fin 3 → ℝ)
    (a' b' : ℝ) (hr : 0 < stokesCartesianRadius x)
    (hA : HasDerivAt A a' (stokesCartesianRadius x))
    (hB : HasDerivAt B b' (stokesCartesianRadius x)) :
    (∑ i : Fin 3, deriv (fun t : ℝ => stokesCartesianVelocity A B e (Function.update x i t) i)
      (x i)) =
      (a' / stokesCartesianRadius x + stokesCartesianRadius x * b' +
        4 * B (stokesCartesianRadius x)) * (∑ j, e j * x j) := by
  sorry

theorem stokes_sphere_cartesian_incompressibility (a U : ℝ) (e x : Fin 3 → ℝ)
    (hr : 0 < stokesCartesianRadius x) :
    (∑ i : Fin 3, deriv (fun t : ℝ =>
      stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e
        (Function.update x i t) i) (x i)) = 0 := by
  sorry

end Coelestis.ContinuumMechanics
