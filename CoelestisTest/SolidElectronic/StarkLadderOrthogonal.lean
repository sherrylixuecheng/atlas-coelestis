import Coelestis.SolidElectronic.StarkLadderOrthogonal

/-! BS-18 · Orthogonality at nonzero hopping and the site-state limit. -/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

example : ⟪starkL2State 1 1 0, starkL2State 1 1 1⟫_ℂ = 0 :=
  stark_l2_orthogonal 1 1 (by norm_num) (by norm_num)

example : starkL2State 0 1 2 2 = 1 := by
  change starkState 0 1 2 2 = 1
  simp [starkState_zero_hopping]

end Coelestis.SolidElectronic
