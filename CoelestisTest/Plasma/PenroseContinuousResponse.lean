import Coelestis.Plasma.PenroseContinuousResponse

/-! # Zero derivative quotient gives zero response at all phase speeds. -/
set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory

example (s : ℝ) : penroseImaginaryResponse (fun _ => 0) s = 0 := by
  simp [penroseImaginaryResponse]

example : Continuous (penroseImaginaryResponse (fun _ => 0)) :=
  (penrose_imaginary_response_limits _ (integrable_zero _ _ _)).1

end Coelestis.Plasma
