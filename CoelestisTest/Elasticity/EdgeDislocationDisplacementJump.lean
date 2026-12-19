import Coelestis.Elasticity.EdgeDislocationDisplacementJump

/-! # Traces at the negative unit point for a unit Burgers vector. -/
set_option autoImplicit false
namespace Coelestis.Elasticity

open Filter
open scoped Topology

example : Tendsto (edgeDisplacementX 1 (1 / 4) (-1)) (𝓝[>] 0) (𝓝 (1 / 2)) :=
  (edge_displacement_burgers_jump 1 (1 / 4) (-1) (by norm_num) (by norm_num)).1

example : edgeDisplacementY 0 (1 / 4) (-1) 0 = 0 := by simp [edgeDisplacementY]

end Coelestis.Elasticity
