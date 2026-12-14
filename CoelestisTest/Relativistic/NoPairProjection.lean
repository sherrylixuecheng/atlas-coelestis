import Coelestis.Relativistic.NoPairProjection
import Mathlib.Tactic.NormNum

/-!
# RQ-08 · Known-answer checks for the no-pair projection

Two product configurations can have the same sum of reference energies even though
only one has two strictly positive energies. The projector keeps the latter.
-/

namespace Coelestis.Relativistic

open Matrix

private def testEnergies (i : Fin 4) : ℝ :=
  if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else -1

private def testHamiltonian : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := fun _ _ => 1

example : testHamiltonian.IsHermitian := by
  ext i j
  simp [testHamiltonian]

example :
    testEnergies 0 + testEnergies 1 = testEnergies 2 + testEnergies 3 ∧
      noPairProjector testEnergies (0, 1) (0, 1) = 1 ∧
      noPairProjector testEnergies (2, 3) (2, 3) = 0 := by
  rw [noPairProjector_eq_diagonal]
  norm_num [testEnergies]

example :
    noPairHamiltonian testEnergies testHamiltonian (0, 1) (1, 0) = 1 ∧
      noPairHamiltonian testEnergies testHamiltonian (0, 1) (2, 3) = 0 := by
  simp only [noPairHamiltonian_apply]
  norm_num [testEnergies, testHamiltonian]

end Coelestis.Relativistic
