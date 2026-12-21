import Coelestis.ContinuumMechanics.StokesSphereParent

/-! FL-06 · Non-vacuity and known drag answer for the parent contract. -/
set_option autoImplicit false
namespace CoelestisTest.ContinuumMechanics
open Coelestis.ContinuumMechanics

example : ∃ (a μ U : ℝ) (e : Fin 3 → ℝ), 0 < a ∧
    stokesSphereForce a μ U e 2 = 6 * Real.pi * μ * a * U * e 2 := by
  refine ⟨1, 2, 1, ![0, 0, 1], by norm_num, ?_⟩
  rw [stokes_sphere_cartesian_drag _ _ _ _ _ (by norm_num)]

example (a μ U : ℝ) (e : Fin 3 → ℝ) (ha : 0 < a) := by
  exact stokes_drag_parent_contract a μ U e ha
end CoelestisTest.ContinuumMechanics
