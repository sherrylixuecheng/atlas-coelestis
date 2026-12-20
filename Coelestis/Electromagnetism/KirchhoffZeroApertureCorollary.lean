import Coelestis.Electromagnetism.KirchhoffObliquityError

set_option autoImplicit false
namespace Coelestis.Electromagnetism

/-- With zero aperture weight, the obliquity error bound vanishes. -/
theorem kirchhoff_zero_weight_aperture_error
    (k z S : ℝ) (A : Set ScreenPlane) (x : ScreenPlane)
    (hz : 0 < z) (hS : 0 ≤ S) :
    ‖∫ r in A, (0 : ℂ) *
      (kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r)‖ = 0 := by
  simp

end Coelestis.Electromagnetism
