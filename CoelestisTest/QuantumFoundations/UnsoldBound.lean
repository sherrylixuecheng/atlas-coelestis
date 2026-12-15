import Coelestis.QuantumFoundations.UnsoldBound

/-!
# QM-20 · A two-level system saturates the closure bound

The excitation gap is 2. The perturbation has ground-state expectation 3 and
a unit imaginary transition amplitude, so the variance is 1 and the shift is −1/2.
-/

namespace Coelestis.QuantumFoundations.Test

open FQChem.StatePrep.PerturbationTheory

private def energies : Fin 2 → ℝ := ![0, 2]

private def perturbation : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![3, -Complex.I], ![Complex.I, 0]]

private theorem perturbation_hermitian : perturbation.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [perturbation]

private theorem positive_gap (i : Fin 2) (hi : i ≠ 0) : 2 ≤ energies i - energies 0 := by
  fin_cases i <;> simp_all [energies]

/-- A positive gap and a Hermitian perturbation with nonzero variance realize the bound. -/
example : quadraticShift energies perturbation 0 ≤ 0 ∧
    |quadraticShift energies perturbation 0| ≤
      (((perturbation * perturbation) 0 0).re - (perturbation 0 0).re ^ 2) / 2 :=
  unsold_second_order_bound energies perturbation 0 2 perturbation_hermitian (by norm_num)
    positive_gap

private theorem excitedLabel : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by
  decide

/-- The exact quadratic coefficient and variance attain equality. -/
example : quadraticShift energies perturbation 0 = -(1 / 2) ∧
    ((perturbation * perturbation) 0 0).re - (perturbation 0 0).re ^ 2 = 1 := by
  constructor
  · norm_num [quadraticShift, excitedLabel, energies, perturbation]
  · norm_num [Matrix.mul_apply, Fin.sum_univ_two, perturbation, Complex.I_sq]

end Coelestis.QuantumFoundations.Test
