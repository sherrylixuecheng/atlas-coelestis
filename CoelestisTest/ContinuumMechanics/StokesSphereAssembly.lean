import Coelestis.ContinuumMechanics.StokesSphereAssembly

/-! FL-06 · Basic witness for the assembled explicit sphere solution. -/
set_option autoImplicit false
namespace CoelestisTest.ContinuumMechanics
open Coelestis.ContinuumMechanics

example (a U : ℝ) (e : Fin 3 → ℝ) (ha : 0 < a) :
    ∀ x, stokesCartesianRadius x = a →
      ∀ i, stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e x i = 0 := by
  exact stokes_sphere_cartesian_no_slip a U e ha

example : ∃ (a μ U : ℝ) (e : Fin 3 → ℝ), 0 < a ∧
    stokesSphereForce a μ U e 2 = 6 * Real.pi * μ * a * U * e 2 := by
  refine ⟨1, 2, 1, ![0, 0, 1], by norm_num, ?_⟩
  rw [stokes_sphere_cartesian_drag _ _ _ _ _ (by norm_num)]
end CoelestisTest.ContinuumMechanics
