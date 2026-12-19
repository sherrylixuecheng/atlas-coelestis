import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import CoelestisStatements.ContinuumMechanics.StokesSphereDrag

/-!
# FL-43 · Stokes sphere stream function in the axisymmetric reduction

Use the stream function f(r) sin² θ for a sphere of radius a > 0 and an
incident stream of speed U. The radial operator is L f = f″ − 2 f/r².
The explicit f has a double zero at the wall and solves L² f = 0 on
r > a because L f is proportional to 1/r. The reduction from the full
Cartesian Stokes system and uniqueness among all exterior flows are separate.
-/

namespace Coelestis.ContinuumMechanics

/-- The radial amplitude of the classical axisymmetric Stokes stream function. -/
noncomputable def stokesSphereStream (a U r : ℝ) : ℝ :=
  U * (r ^ 2 / 2 - 3 * a * r / 4 + a ^ 3 * r⁻¹ / 4)

/-- The reduced spherical Stokes operator on the stream function amplitude. -/
noncomputable def stokesRadialOp (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r - 2 * f r / r ^ 2

/-- The classical radial stream function solves the exterior reduced Stokes
equation and satisfies both no-slip wall conditions. -/
theorem stokes_sphere_stream_solves {a : ℝ} (ha : 0 < a) (U : ℝ) :
    stokesSphereStream a U a = 0 ∧ deriv (stokesSphereStream a U) a = 0 ∧
      ∀ r > a, stokesRadialOp (stokesRadialOp (stokesSphereStream a U)) r = 0 := by
  sorry

/-- The stream function gives the tangential velocity used in the surface
drag computation. In the axisymmetric convention the velocity is minus
the radial-amplitude derivative times sin θ divided by r. -/
theorem stokes_sphere_stream_tangential_velocity {a U r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    -deriv (stokesSphereStream a U) r * Real.sin θ / r =
      stokesTangentialVelocity a U θ r := by
  sorry

end Coelestis.ContinuumMechanics
