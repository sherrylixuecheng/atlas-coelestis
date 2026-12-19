import Coelestis.QuantumFieldTheory.KallenLehmannShellMeasure

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

example : Real.sqrt ((4 : ℝ) + ∑ j : Fin 3, ((0 : Fin 3 → ℝ) j)^2) = 2 := by
  norm_num

end Coelestis.QuantumFieldTheory
