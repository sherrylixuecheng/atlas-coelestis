import Coelestis.Elasticity.TransientGainLongTime

set_option autoImplicit false

namespace Coelestis.Elasticity

open Filter
open scoped Topology

example : FilamentFracture.gain 1 3 0 = 1 := by
  norm_num [FilamentFracture.gain, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]

example : Tendsto (FilamentFracture.gain 1 3) atTop (𝓝 0) :=
  nonnormal_gain_tendsto_zero one_pos (by norm_num)

end Coelestis.Elasticity
