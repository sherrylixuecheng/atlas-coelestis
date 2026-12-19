import Coelestis.ClassicalMechanics.CyclicQuadraticReconstruction

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

example (v : ℝ) : 2 * v = 6 ↔ v = 3 := by
  rw [cyclic_quadratic_velocity 2 6 v (by norm_num)]
  norm_num

example (t : ℝ) : (fun s : ℝ => 5 + 3 * s) t = 5 + (6 / 2 : ℝ) * t := by
  apply cyclic_quadratic_reconstruction 2 6 5 (by norm_num)
    (fun s => 5 + 3 * s) ?_ (by norm_num)
  intro s
  convert (hasDerivAt_const s (5 : ℝ)).add ((hasDerivAt_id' s).const_mul 3) using 1
  norm_num

end Coelestis.ClassicalMechanics
