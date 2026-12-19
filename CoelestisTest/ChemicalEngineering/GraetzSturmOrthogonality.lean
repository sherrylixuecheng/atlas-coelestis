import Coelestis.ChemicalEngineering.GraetzSturmOrthogonality

/-! Known-answer checks for `GraetzSturmOrthogonality`. -/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open MeasureTheory

example : (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (0 : ℝ)^2) = 0 := by
  simp

example : graetzRadialWeight (1 / 2) = 3 / 8 := by norm_num [graetzRadialWeight]

end Coelestis.ChemicalEngineering
