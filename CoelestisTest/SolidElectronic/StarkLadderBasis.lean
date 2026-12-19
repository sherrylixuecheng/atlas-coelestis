import Coelestis.SolidElectronic.StarkLadderBasis

/-! BS-18 · A Hilbert basis for nonzero hopping and nonzero field. -/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

noncomputable example : HilbertBasis ℤ ℂ (lp (fun _ : ℤ => ℂ) 2) :=
  starkHilbertBasis 1 1 (by norm_num)

example : ‖starkUnitState 1 1 0‖ = 1 :=
  (stark_unit_orthonormal 1 1 (by norm_num)).norm_eq_one 0

end Coelestis.SolidElectronic
