import Coelestis.QuantumFieldTheory.ScalarPropagatorJump

/-! # Known answers and a test-function witness for QF-139 -/

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

-- At the center of the pole with regulator 2, the jump has imaginary part −1.
example : (scalarPropagatorJump 0 2).im = -1 := by
  rw [scalarPropagatorJump_im]
  norm_num

-- A bounded continuous test function with nonzero value at the pole.
example :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, scalarPropagatorJump (x - 1) ε)
      (𝓝[>] 0) (𝓝 (↑(-2 * Real.pi) * Complex.I)) := by
  simpa using scalarPropagatorJump_tendsto (1 : ℝ →ᵇ ℝ) 1

end Coelestis.QuantumFieldTheory
