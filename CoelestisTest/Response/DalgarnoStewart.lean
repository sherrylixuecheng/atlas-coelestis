import Coelestis.Response.DalgarnoStewart
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for RS-12

The two-level model has a simple ground level and complex Hermitian perturbations.
The two amplitudes are opposite imaginary numbers.
-/

namespace Coelestis.Response.DalgarnoStewartTest

open FQChem.StatePrep.PerturbationTheory Matrix

private def energies : Fin 2 → ℝ := ![0, 1]
private def perturbationA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def perturbationB : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; -Complex.I, 0]

example : interchangeAmplitude energies perturbationA perturbationB 0 = Complex.I ∧
    interchangeAmplitude energies perturbationB perturbationA 0 = -Complex.I := by
  constructor <;>
    norm_num [interchangeAmplitude, firstResponse, Fin.sum_univ_two, energies,
      perturbationA, perturbationB]

example :
    interchangeAmplitude energies perturbationA perturbationB 0 =
      (starRingEnd ℂ) (interchangeAmplitude energies perturbationB perturbationA 0) := by
  apply dalgarnoStewart_interchange
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · norm_num [energies]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [perturbationA]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [perturbationB]

end Coelestis.Response.DalgarnoStewartTest
