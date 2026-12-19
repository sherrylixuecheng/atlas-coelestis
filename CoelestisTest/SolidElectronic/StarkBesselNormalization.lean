import Coelestis.SolidElectronic.StarkBesselNormalization

/-! BS-18 · Exact norm at nonzero hopping and field. -/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

example : ‖starkL2State 1 1 0‖ = 1 := stark_l2_state_norm_one 1 1 0

end Coelestis.SolidElectronic
