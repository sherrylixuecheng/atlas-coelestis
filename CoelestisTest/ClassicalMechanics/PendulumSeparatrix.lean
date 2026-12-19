import Coelestis.ClassicalMechanics.PendulumSeparatrix

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Filter
open scoped Topology

example : deriv (fun t : ℝ => 2 * Real.arctan (Real.sinh (2 * t))) 0 = 4 := by
  rw [(pendulum_separatrix_ode 2 0).1]
  norm_num

example : Tendsto (fun t : ℝ => 2 * Real.arctan (Real.sinh (1 * t))) atTop (𝓝 Real.pi) :=
  (pendulum_separatrix_limits (ω := 1) one_pos).2

end Coelestis.ClassicalMechanics
