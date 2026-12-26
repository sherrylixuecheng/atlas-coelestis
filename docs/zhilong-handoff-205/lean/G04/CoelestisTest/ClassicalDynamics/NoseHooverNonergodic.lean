import Coelestis.ClassicalDynamics.NoseHooverNonergodic

/-! MD-07 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.ClassicalDynamics

/-- Non-vacuity: a free particle in the plane rests while the thermostat drifts. -/
example : IsNoseHooverOrbit 1 1 1 (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : ℝ))
    (fun _ => 0) (fun _ => 0) (fun t => 0 + (0 - ((2 : ℕ) : ℝ) / 1) / 1 * t) :=
  noseHoover_rest_orbit 1 1 1 0 _ 0 (by simp)

/-- The free potential is central. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    x 0 * fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : ℝ)) x
        (EuclideanSpace.single 1 1) =
      x 1 * fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : ℝ)) x
        (EuclideanSpace.single 0 1) := by
  simp

/-- Known answer: position `e₀` and momentum `e₁` have angular momentum `1`. -/
example : planarAngularMomentum (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 1 := by
  simp [planarAngularMomentum]

end Coelestis.ClassicalDynamics
