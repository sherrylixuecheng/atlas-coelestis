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

end Coelestis.SolidElectronic
