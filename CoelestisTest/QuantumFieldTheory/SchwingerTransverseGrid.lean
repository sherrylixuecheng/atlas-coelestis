import Coelestis.QuantumFieldTheory.SchwingerTransverseGrid

/-! QF-130 · A positive and negative momentum on the same grid scale, and the grid vacuum-decay
limit at `b = m = L = 1`. -/
set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example :
    schwingerGridPoint 1 (3 / 4) = 1 / 2 ∧
    schwingerGridPoint 1 (-3 / 4) = -1 := by
  norm_num [schwingerGridPoint]

-- The registered theorem applied at field strength, mass and length all equal to one.
example : Tendsto (fun n : ℕ => (2 / (1 * (2 * Real.pi) ^ 2)) *
      (∫ p : ℝ × ℝ,
        -Real.log ((1 - schwingerModeOccupation 1 1 (schwingerGridPoint n p.1)
          (schwingerGridPoint n p.2)) ^
          (schwingerLongitudinalBins 1 1 ((n : ℝ) + 1)).card) / ((n : ℝ) + 1)))
      atTop (𝓝 ((1 : ℝ) ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
        Real.exp (-(n + 1 : ℝ) * Real.pi * 1 ^ 2 / 1) / (n + 1 : ℝ) ^ 2)) :=
  schwinger_grid_vacuum_decay 1 1 1 one_pos one_pos one_pos

-- Known answer for the occupation: zero transverse momentum at `b = 1`, `m = 0` gives `1`.
example : schwingerModeOccupation 1 0 0 0 = 1 := by
  norm_num [schwingerModeOccupation]

end Coelestis.QuantumFieldTheory
