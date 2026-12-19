import Coelestis.QuantumFieldTheory.SchwingerLongitudinalBins

/-! Known-answer checks for `SchwingerLongitudinalBins`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : (schwingerLongitudinalBins (2 * Real.pi) 1 3).card = 3 := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  norm_num [schwingerLongitudinalBins, div_self hπ]

end Coelestis.QuantumFieldTheory
