import Coelestis.SolidElectronic.TwoBandGappedProjector

/-! # The diagonal levels +1 and −1 have a rank-one lower projector. -/
set_option autoImplicit false
namespace Coelestis.SolidElectronic

open Matrix
open scoped Matrix

example : Matrix.trace (twoBandLowerProjector 1 0 0) = 1 :=
  (twoBand_lower_projector 1 0 0 (by norm_num)).2.1

example : twoBandCentered 1 0 0 1 1 = -1 := by
  norm_num [twoBandCentered]

/-- A non-diagonal gapped model `[[3, 4], [4, -3]]` (`a² + bc = 25`): the explicit lower
projector is idempotent, has unit trace and is an eigenprojector of the centered matrix. -/
example :
    let P := twoBandLowerProjector 3 4 4
    let r := Complex.sqrt (3 ^ 2 + 4 * 4)
    P * P = P ∧ Matrix.trace P = 1 ∧ twoBandCentered 3 4 4 * P = (-r) • P :=
  twoBand_lower_projector 3 4 4 (by norm_num)

end Coelestis.SolidElectronic
