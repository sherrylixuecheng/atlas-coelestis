import Coelestis.SolidElectronic.StarkLadderBasis

/-! BS-45 · A Hilbert basis for nonzero hopping and nonzero field (part of BS-17). -/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

noncomputable example : HilbertBasis ℤ ℂ (lp (fun _ : ℤ => ℂ) 2) :=
  starkHilbertBasis 1 1 (by norm_num)

example : ‖starkUnitState 1 1 0‖ = 1 :=
  (stark_unit_orthonormal 1 1 (by norm_num)).norm_eq_one 0

/-- Orthonormality at `t = 3` and a negative field `Δ = -2`: distinct rungs `-1` and `4`
are orthogonal and each has unit norm. -/
example : ⟪starkUnitState 3 (-2) (-1), starkUnitState 3 (-2) 4⟫_ℂ = 0 ∧
    ‖starkUnitState 3 (-2) 4‖ = 1 :=
  ⟨(stark_unit_orthonormal 3 (-2) (by norm_num)).2 (by norm_num),
    (stark_unit_orthonormal 3 (-2) (by norm_num)).norm_eq_one 4⟩

end Coelestis.SolidElectronic
