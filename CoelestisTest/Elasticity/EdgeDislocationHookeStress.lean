import Coelestis.Elasticity.EdgeDislocationHookeStress

/-! EA-20 · The Cartesian shear is zero on the first-quadrant diagonal. -/

set_option autoImplicit false

namespace Coelestis.Elasticity

example : 2 * (1 : ℝ) * ((deriv (edgeDisplacementX 1 0 1) 1 +
    deriv (fun x => edgeDisplacementY 1 0 x 1) 1) / 2) = 0 := by
  have h := (edge_displacement_Hooke_stress 1 1 0 1 1 (by norm_num) (by norm_num)
    (by norm_num)).2.2.1
  simpa using h

end Coelestis.Elasticity
