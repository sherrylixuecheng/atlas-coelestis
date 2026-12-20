import Coelestis.ContinuumMechanics.StokesSphereTraction

/-! FL-06 · Unit sphere pole and nonzero drag in an axial incident stream. -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics
open scoped Real

example : stokesCartesianRadius (stokesSpherePoint 1 0 0) = 1 := by
  norm_num [stokesCartesianRadius, stokesSpherePoint, Fin.sum_univ_three]

example : stokesSphereTraction 1 2 1 ![0, 0, 1] (stokesSpherePoint 1 0 0) 2 = 3 := by
  have hr : stokesCartesianRadius (stokesSpherePoint 1 0 0) = 1 := by
    norm_num [stokesCartesianRadius, stokesSpherePoint, Fin.sum_univ_three]
  rw [stokes_sphere_cartesian_traction 1 2 1 ![0, 0, 1] (stokesSpherePoint 1 0 0) 2
    (by norm_num) hr]
  norm_num

example : stokesSphereForce 1 2 1 ![0, 0, 1] 2 = 12 * π := by
  rw [stokes_sphere_cartesian_drag _ _ _ _ _ (by norm_num)]
  norm_num <;> ring

end CoelestisTest.ContinuumMechanics

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

example :
    (stokes_sphere_cartesian_solution_drag 1 2 1 ![0, 0, 1] (by norm_num)) := by
  exact stokes_sphere_cartesian_solution_drag 1 2 1 ![0, 0, 1] (by norm_num)

example :
    (stokes_sphere_cartesian_solution_drag_with_far_field_bound 1 2 1 ![0, 0, 1] (by norm_num)) := by
  exact stokes_sphere_cartesian_solution_drag_with_far_field_bound 1 2 1 ![0, 0, 1] (by norm_num)

end CoelestisTest.ContinuumMechanics
