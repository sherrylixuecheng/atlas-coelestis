import Coelestis.Electromagnetism.KirchhoffObliquityError
namespace Coelestis.Electromagnetism
/-- The aperture estimate specializes to a zero trace, giving zero field error. -/
theorem kirchhoff_zero_trace_error
    (k z S : ℝ) (A : Set ScreenPlane) (x : ScreenPlane) (hz : 0 < z)
    (hS : 0 ≤ S) :
    ‖∫ r in A, (0 : ℂ) * (kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r)‖ ≤ 0 := by
  simp
end Coelestis.Electromagnetism
