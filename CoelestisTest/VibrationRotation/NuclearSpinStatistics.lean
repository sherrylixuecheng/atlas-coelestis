import Coelestis.VibrationRotation.NuclearSpinStatistics

/-! # VR-11 · Nuclear-spin statistical weights for hydrogen and deuterium -/

namespace Coelestis.VibrationRotation

-- A spin-½ singlet belongs to the allowed sector at J = 0.
example :
    (fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : ℂ)
      else if i = 1 ∧ j = 0 then -1 else 0) ∈ rotationalSpinSector 1 0 := by
  intro i j
  change (if j = 0 ∧ i = 1 then (1 : ℂ) else if j = 1 ∧ i = 0 then -1 else 0) =
    -1 * (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0)
  fin_cases i <;> fin_cases j <;> norm_num

-- H₂: even J combines with the singlet, odd J with the triplet.
example : Module.finrank ℂ (rotationalSpinSector 1 0) = 1 := by
  rw [finrank_rotationalSpinSector]
  decide

example : Module.finrank ℂ (rotationalSpinSector 1 1) = 3 := by
  rw [finrank_rotationalSpinSector]
  decide

-- D₂: exchange is bosonic and the even/odd weights are 6 and 3.
example : Module.finrank ℂ (rotationalSpinSector 2 0) = 6 := by
  rw [finrank_rotationalSpinSector]
  decide

example : Module.finrank ℂ (rotationalSpinSector 2 1) = 3 := by
  rw [finrank_rotationalSpinSector]
  decide

end Coelestis.VibrationRotation
