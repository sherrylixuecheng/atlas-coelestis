import Coelestis.ContinuumMechanics.StokesSphereTraction

/-!
# FL-06 · Assembly of the explicit Cartesian Stokes sphere solution

The assembly collects the already proved Cartesian incompressibility, momentum,
wall no-slip, and integrated traction results. It covers the prescribed explicit
sphere profile and does not assert exterior uniqueness.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open scoped BigOperators

/-- The explicit Cartesian Stokes sphere velocity vanishes on the sphere. -/
theorem stokes_sphere_cartesian_no_slip (a U : ℝ) (e : Fin 3 → ℝ) (ha : 0 < a) :
    ∀ x, stokesCartesianRadius x = a →
      ∀ i, stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e x i = 0 := by
  intro x hx i
  simp only [stokesCartesianVelocity]
  rw [hx]
  rw [stokes_sphere_wall_momentum a U U ha |>.1,
    stokes_sphere_wall_momentum a U U ha |>.2.1]
  simp

/-- The explicit Cartesian Stokes sphere field is divergence-free and solves the
stationary momentum equation outside the sphere, satisfies no slip at the wall,
and has the classical total traction. -/
theorem stokes_sphere_cartesian_solution_drag_assembly (a μ U : ℝ) (e : Fin 3 → ℝ) (ha : 0 < a) :
    let u := stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e
    let p := fun x => stokesSpherePressure a μ U (stokesCartesianRadius x) * (∑ j, e j * x j)
    (∀ x, a ≤ stokesCartesianRadius x →
      (∑ i, stokesPartial (fun y => u y i) i x) = 0 ∧
        ∀ i, μ * (∑ j, stokesPartial (stokesPartial (fun y => u y i) j) j x) =
          stokesPartial p i x) ∧
    (∀ x, stokesCartesianRadius x = a → ∀ i, u x i = 0) ∧
    (∀ i, stokesSphereForce a μ U e i = 6 * Real.pi * μ * a * U * e i) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hr : 0 < stokesCartesianRadius x := lt_of_lt_of_le ha hx
    constructor
    · exact stokes_sphere_cartesian_incompressibility a U e x hr
    · intro i
      exact stokes_sphere_cartesian_momentum a μ U e x i ha hx
  · intro x hx i
    simp only [stokesCartesianVelocity]
    rw [hx]
    rw [stokes_sphere_wall_momentum a U U ha |>.1,
      stokes_sphere_wall_momentum a U U ha |>.2.1]
    simp
  · intro i
    exact stokes_sphere_cartesian_drag a μ U e i ha

end Coelestis.ContinuumMechanics
