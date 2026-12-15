import Coelestis.StatMech.EnsembleEquivalence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! SM-15 regression tests for a missing entropy point under canonical reconstruction. -/

namespace Coelestis.StatMech

private def testEnergy (i : Fin 3) : ℝ := i.val

private def testEntropy (i : Fin 3) : ℝ := if i = 1 then 0 else 1

-- The zero-slope line through the lower-energy end supports the entropy data.
example : shellReconstructedEntropy testEnergy testEntropy 0 = 1 := by
  have h := shell_reconstructedEntropy_eq_of_supports testEnergy testEntropy 0 0 (by
    intro i
    fin_cases i <;> norm_num [testEnergy, testEntropy])
  simpa [testEntropy] using h

-- The canonical biconjugate lies strictly above the entropy of the middle shell.
example : 0 < shellReconstructedEntropy testEnergy testEntropy 1 := by
  have h := shell_entropy_lt_reconstructed_of_chord testEnergy testEntropy 1 0 2 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num [testEnergy]) (by norm_num [testEntropy])
  simpa [testEntropy] using h

-- At the middle shell the biconjugate criterion forbids every supporting slope.
example : shellReconstructedEntropy testEnergy testEntropy 1 ≠ testEntropy 1 := by
  intro heq
  obtain ⟨β, hs⟩ := (shell_reconstructedEntropy_eq_iff_support testEnergy testEntropy 1).1 heq
  have hleft := hs 0
  have hright := hs 2
  norm_num [testEntropy, testEnergy] at hleft hright
  linarith

-- A single shell saturates the finite Laplace bound regardless of its two input densities.
example : shellLogFreeEnergy (fun _ : Unit => 2) (fun _ => 3) 4 5 = 5 := by
  norm_num [shellLogFreeEnergy, Real.log_exp]

end Coelestis.StatMech
