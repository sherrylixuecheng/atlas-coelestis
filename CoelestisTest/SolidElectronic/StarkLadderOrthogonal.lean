import Coelestis.SolidElectronic.StarkLadderOrthogonal

/-! Orthogonality at nonzero hopping and the site-state limit (supporting module, used by BS-45). -/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

example : ⟪starkL2State 1 1 0, starkL2State 1 1 1⟫_ℂ = 0 :=
  stark_l2_orthogonal 1 1 (by norm_num) (by norm_num)

example : starkL2State 0 1 2 2 = 1 := by
  change starkState 0 1 2 2 = 1
  simp [starkState_zero_hopping]

/-- Orthogonality at `t = 3`, `Δ = -2` between the non-adjacent rungs `-1` and `4`. -/
example : ⟪starkL2State 3 (-2) (-1), starkL2State 3 (-2) 4⟫_ℂ = 0 :=
  stark_l2_orthogonal 3 (-2) (by norm_num) (by norm_num)

end Coelestis.SolidElectronic
