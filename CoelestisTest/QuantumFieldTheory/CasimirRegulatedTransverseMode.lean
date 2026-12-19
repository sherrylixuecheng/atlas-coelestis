import Coelestis.QuantumFieldTheory.CasimirRegulatedTransverseMode

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : (∫ x in (0 : ℝ)..1, x^2 * Real.exp (-1 * x)) =
    2 - Real.exp (-1) * 5 := by
  convert casimir_regulated_frequency_integral 1 0 1 (by norm_num) using 1 <;> norm_num

end Coelestis.QuantumFieldTheory
