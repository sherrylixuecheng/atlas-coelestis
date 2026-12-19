import Coelestis.Spectroscopy.RectangularLagReduction

/-! Known-answer checks for `RectangularLagReduction`. -/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

open MeasureTheory Set

example : volume.real {s : ℝ | s ∈ Icc 0 4 ∧ (-1 : ℝ) + s ∈ Icc 0 4} = 3 := by
  rw [rectangular_lag_overlap_volume]
  norm_num

end Coelestis.Spectroscopy
