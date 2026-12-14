import Coelestis.Intermolecular.AxialMultipole
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for IM-01 · Axial multipole expansion

Both distributions have unit charge at local offset 0 and negative unit charge at
local offset 1. The origins are separated by 3, so the support condition holds.
-/

namespace Coelestis.Intermolecular.Test

private def offsets (i : Fin 2) : ℝ := if i = 0 then 0 else 1

private def charges (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The expansion converges to the four pair terms, totaling `-1/12`. -/
example : HasSum (fun n : ℕ ↦ axialMultipoleCoeff charges offsets charges offsets n /
    (3 : ℝ) ^ (n + 1)) (-(1 / 12 : ℝ)) := by
  have hsep : ∀ i j : Fin 2, |offsets i - offsets j| < (3 : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [offsets]
  have hEnergy : axialCoulombEnergy charges offsets charges offsets 3 = -(1 / 12 : ℝ) := by
    norm_num [axialCoulombEnergy, Fin.sum_univ_two, charges, offsets]
  rw [← hEnergy]
  exact axialCoulombEnergy_hasSum charges offsets charges offsets (by norm_num) hsep

/-- Both net charges vanish and the equal axial dipoles give coefficient `-2`. -/
example : axialMultipoleCoeff charges offsets charges offsets 2 = -2 := by
  rw [axialMultipoleCoeff_two]
  norm_num [axialMoment, Fin.sum_univ_two, charges, offsets]

end Coelestis.Intermolecular.Test
