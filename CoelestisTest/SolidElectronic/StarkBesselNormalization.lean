import Coelestis.SolidElectronic.StarkBesselNormalization

/-! BS-17 · Exact norm at nonzero hopping and field. -/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

example : ‖starkL2State 1 1 0‖ = 1 := stark_l2_state_norm_one 1 1 0

/-- Exact unit norm at a different hopping and a negative field: `t = 3`, `Δ = -2`, rung `5`. -/
example : ‖starkL2State 3 (-2) 5‖ = 1 := stark_l2_state_norm_one 3 (-2) 5

end Coelestis.SolidElectronic
