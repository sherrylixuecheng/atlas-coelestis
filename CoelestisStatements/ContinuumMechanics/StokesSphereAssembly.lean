import CoelestisStatements.ContinuumMechanics.StokesSphereTraction

/-! FL-06 · Assembly statement for the explicit Cartesian Stokes sphere solution. -/

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics
open scoped BigOperators

/-- The explicit Cartesian Stokes sphere velocity vanishes on the sphere. -/
theorem stokes_sphere_cartesian_no_slip (a U : ℝ) (e : Fin 3 → ℝ) (ha : 0 < a) :
    ∀ x, stokesCartesianRadius x = a →
      ∀ i, stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e x i = 0 := by sorry

/-- Assembly contract for the explicit Cartesian Stokes sphere solution. -/
theorem stokes_sphere_cartesian_solution_drag_assembly (a μ U : ℝ) (e : Fin 3 → ℝ) (ha : 0 < a) :
    let u := stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e
    let p := fun x => stokesSpherePressure a μ U (stokesCartesianRadius x) * (∑ j, e j * x j)
    (∀ x, a ≤ stokesCartesianRadius x →
      (∑ i, stokesPartial (fun y => u y i) i x) = 0 ∧
        ∀ i, μ * (∑ j, stokesPartial (stokesPartial (fun y => u y i) j) j x) =
          stokesPartial p i x) ∧
    (∀ x, stokesCartesianRadius x = a → ∀ i, u x i = 0) ∧
    (∀ i, stokesSphereForce a μ U e i = 6 * Real.pi * μ * a * U * e i) := by sorry
end Coelestis.ContinuumMechanics
