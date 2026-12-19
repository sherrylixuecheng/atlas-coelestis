import Coelestis.Electromagnetism.KirchhoffObliquityError

/-! Known-answer checks for `KirchhoffObliquityError`. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

example (x : ScreenPlane) :
    kirchhoffGreenNormalDeriv 2 1 x x = kirchhoffParaxialNormal 2 1 x x := by
  have h := kirchhoff_paraxial_normal_error 2 1 x x (by norm_num)
  norm_num at h
  exact sub_eq_zero.mp h

end Coelestis.Electromagnetism
