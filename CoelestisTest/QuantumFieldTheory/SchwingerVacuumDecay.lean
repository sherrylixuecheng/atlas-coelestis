import Coelestis.QuantumFieldTheory.SchwingerVacuumDecay

open MeasureTheory Coelestis.QuantumFieldTheory

set_option autoImplicit false

-- Positive unit field and mass give the expected zero-transverse-momentum occupation.
example : schwingerModeOccupation 1 1 0 0 = Real.exp (-Real.pi) := by
  norm_num [schwingerModeOccupation]

-- For unit field and mass the first transverse moment gives the leading rate coefficient.
example :
    (2 / (2 * Real.pi) ^ 3) *
      (∫ p : ℝ × ℝ, schwingerModeOccupation 1 1 p.1 p.2) =
    Real.exp (-Real.pi) / (4 * Real.pi ^ 3) := by
  simpa [div_eq_mul_inv, mul_comm] using
    schwinger_transverse_moment 1 1 1 (by norm_num) (by decide)
