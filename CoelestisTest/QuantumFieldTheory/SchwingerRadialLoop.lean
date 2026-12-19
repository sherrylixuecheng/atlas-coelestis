import Coelestis.QuantumFieldTheory.SchwingerRadialLoop

/-! QF-03 · Positive denominator and nonzero cutoff give the explicit radial value. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : schwingerRadialLoop 1 1 = 1 / 8 := by
  rw [schwinger_radial_loop_cutoff (D := 1) (cutoff := 1) (by norm_num) (by norm_num)]
  norm_num

end Coelestis.QuantumFieldTheory
