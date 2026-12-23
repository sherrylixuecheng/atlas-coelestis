import Coelestis.Elasticity.PeierlsNabarroArctan

/-!
# EA-35 tests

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


/-- Non-unit dislocation `b = 2`, core width `w = 3`, at one core width `x = 3`:
disregistry `1 + (2/π)·arctan 1 = 3/2`. -/
example : pnDisregistry 2 3 3 = 3 / 2 := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [pnDisregistry, div_self (show (3 : ℝ) ≠ 0 by norm_num), Real.arctan_one]
  field_simp
  ring

/-- Principal-value traction limit `b x/(w² + x²) = 6/18 = 1/3` at `b = 2`, `w = 3`, `x = 3`. -/
example : Tendsto (pnCutoffTraction 2 3 3) atTop (𝓝 (1 / 3)) := by
  have h := pnCutoffTraction_tendsto 2 3 3 (by norm_num)
  norm_num at h ⊢
  exact h

end Coelestis.Elasticity.Test
