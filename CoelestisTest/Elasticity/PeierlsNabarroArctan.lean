import Coelestis.Elasticity.PeierlsNabarroArctan

/-!
# EA-10 tests

The unit core has midpoint disregistry one half. At one core width the
principal-value traction is one half for unit Burgers magnitude.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Elasticity.Test

example : pnDisregistry 1 1 0 = 1 / 2 := by
  simp [pnDisregistry]

example :
    Tendsto (pnCutoffTraction 1 1 1) atTop (𝓝 (1 / 2)) := by
  have h := pnCutoffTraction_tendsto 1 1 1 (by norm_num)
  norm_num at h ⊢
  exact h

end Coelestis.Elasticity.Test
