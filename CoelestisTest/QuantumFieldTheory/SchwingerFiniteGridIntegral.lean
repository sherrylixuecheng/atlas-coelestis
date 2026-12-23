import Coelestis.QuantumFieldTheory.SchwingerFiniteGridIntegral

/-!
# Tests for the regulated Schwinger finite-grid sum

Non-vacuity: field `b = 1`, mass `m = 1` and regulator `ε = 1/2` satisfy all hypotheses of
`schwinger_finite_grid_pair_integral`; on a single bin at zero momentum with count one, the
theorem reduces the negative log persistence to one logarithm. Known answers: the regulated
occupation at zero momentum is `exp(-π)/2`, and two bins of occupation `1/2` give
`2 log 2`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Known answer: `ε exp(-π m² / b)` at `b = m = 1`, `ε = 1/2`, zero momentum. -/
example : schwingerRegulatedOccupation 1 1 (1 / 2) 0 0 =
    (1 / 2 : ℝ) * Real.exp (-Real.pi) := by
  simp [schwingerRegulatedOccupation, schwingerModeOccupation]

/-- Known answer: two bins of occupation `1/2` give `-log (1/4) = 2 log 2`. -/
example : -Real.log (spinorVacuumProduct ({0, 1} : Finset ℕ)
    (fun _ => 1) (fun _ => (1 / 2 : ℝ))) =
    2 * Real.log 2 := by
  rw [spinorVacuumProduct]
  norm_num [Real.log_pow]
  rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- Non-vacuity: one bin at zero momentum; the theorem gives the single-mode logarithm. -/
example : -Real.log (spinorVacuumProduct ({0} : Finset ℕ) (fun _ => 1)
      (fun _ => schwingerRegulatedOccupation 1 1 (1 / 2) 0 0)) =
    -Real.log (1 - schwingerRegulatedOccupation 1 1 (1 / 2) 0 0) := by
  have h := schwinger_finite_grid_pair_integral 1 1 (1 / 2) one_pos one_pos
    (by norm_num) (by norm_num) (fun _ : ℕ => ((0 : ℝ), (0 : ℝ))) {0} (fun _ => 1)
  simpa using h

end Coelestis.QuantumFieldTheory
