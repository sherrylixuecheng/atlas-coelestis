import Coelestis.QuantumFieldTheory.SchwingerFiniteGridIntegral

open Coelestis.QuantumFieldTheory
open scoped BigOperators

example : schwingerRegulatedOccupation 1 1 (1 / 2) 0 0 =
    (1 / 2 : ℝ) * Real.exp (-Real.pi) := by
  simp [schwingerRegulatedOccupation, schwingerModeOccupation]

example : -Real.log (spinorVacuumProduct ({0, 1} : Finset ℕ)
    (fun _ => 1) (fun _ => (1 / 2 : ℝ))) =
    2 * Real.log 2 := by
  rw [spinorVacuumProduct]
  norm_num [Real.log_pow]
