import Coelestis.CriticalPhenomena.GHSLocalMoment

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

example : 0 ≤ ∑ q : GHSCell, ghsT q * ghsU q * ghsV q * ghsW q := by
  simpa only [pow_one] using ghs_local_moment 1 1 1 1

example : ghsW (true, false, false, true) = -4 := by
  norm_num [ghsW, ghsSpin]

end Coelestis.CriticalPhenomena
