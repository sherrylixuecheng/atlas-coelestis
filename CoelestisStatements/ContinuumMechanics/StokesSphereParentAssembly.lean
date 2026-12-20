import CoelestisStatements.ContinuumMechanics.StokesSphereAssembly
set_option autoImplicit false
namespace Coelestis.ContinuumMechanics
open scoped BigOperators
/-- Human reference: Stokes' original sphere calculation is reproduced in
Stokes, *On the effect of the internal friction of fluids on the motion of
pendulums*, Trans. Cambridge Phil. Soc. 9 (1851),
https://doi.org/10.1017/CBO9780511702266.  This parent assembly is the
explicit finite Cartesian model; uniqueness and the exterior limit remain
outside its hypotheses. -/
theorem stokes_sphere_parent_assembly (a μ U : ℝ) (e : Fin 3 → ℝ) (ha : 0 < a) :
    let u := stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e
    let p := fun x => stokesSpherePressure a μ U (stokesCartesianRadius x) * (∑ j, e j * x j)
    (∀ x, a ≤ stokesCartesianRadius x →
      (∑ i, stokesPartial (fun y => u y i) i x) = 0 ∧
        ∀ i, μ * (∑ j, stokesPartial (stokesPartial (fun y => u y i) j) j x) =
          stokesPartial p i x) ∧
    (∀ x, stokesCartesianRadius x = a → ∀ i, u x i = 0) ∧
    (∀ i, stokesSphereForce a μ U e i = 6 * Real.pi * μ * a * U * e i) := by
  exact stokes_sphere_cartesian_solution_drag_assembly a μ U e ha
end Coelestis.ContinuumMechanics
