import Coelestis.SolidState.PrimitiveScrewObstruction

namespace Coelestis.SolidState

-- The square of the untranslated screw sends the origin to the unit axial vector.
example :
    primitiveTwofoldScrew 0 (primitiveTwofoldScrew 0 0) = ![0, 0, 1] := by
  rw [primitive_twofold_screw_square]
  ext i
  fin_cases i <;> norm_num

example : ¬ Function.Involutive (primitiveTwofoldScrew ![1, 0, -1]) :=
  primitive_twofold_screw_no_involutive_lift _

end Coelestis.SolidState
