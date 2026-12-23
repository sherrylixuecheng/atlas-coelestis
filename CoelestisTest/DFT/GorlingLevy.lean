import Coelestis.DFT.GorlingLevy

/-!
# Tests for DF-19

The two-level reference has energies 0 and 2. Its only excited state couples
with amplitude 2. The potential terms are constant on the two-state subspace,
so normalized states all have the same expectation of the represented density
observable. The local terms shift the eigenvalue coefficients by −3 and −5.
The known exchange and GL2 coefficients are −1 and −2, respectively.
-/

set_option autoImplicit false

namespace Coelestis.DFT.Test

open Matrix FQChem.StatePrep.PerturbationTheory

private def energy : Fin 2 → ℝ := ![0, 2]
private def interaction : Matrix (Fin 2) (Fin 2) ℂ := !![5, 2; 2, 3]
private def hartreeExchangePotential : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, 3]
private def correlationPotential : Matrix (Fin 2) (Fin 2) ℂ := !![5, 0; 0, 5]
private def response : Fin 2 → ℂ := ![0, -1]

private theorem ground_lt (i : Fin 2) (hi : i ≠ 0) : energy 0 < energy i := by
  fin_cases i <;> simp_all [energy]

private theorem perturbation_hermitian : (interaction - hartreeExchangePotential).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [interaction, hartreeExchangePotential]

private theorem density_fixed : (hartreeExchangePotential.mulVec response 0).re = 0 := by
  simp [hartreeExchangePotential, response, mulVec, dotProduct, Fin.sum_univ_two]

private theorem coefficients : GLCoefficientEquations energy interaction
    hartreeExchangePotential correlationPotential 0 response ![0, -1] 2 (-7) := by
  constructor
  · rfl
  · rfl
  · intro i
    fin_cases i <;> norm_num [energy, response, interaction, hartreeExchangePotential]
  · intro i
    fin_cases i <;>
      norm_num [energy, response, interaction, hartreeExchangePotential, correlationPotential,
        mulVec, dotProduct, Fin.sum_univ_two]

/-- All theorem hypotheses hold together with nonzero coupling and local
potential corrections, and the corrected eigenvalue coefficients have the
expected values. -/
example :
    (2 : ℂ).re + (hartreeExchangePotential 0 0).re - 6 = -1 ∧
    quadraticShift energy (interaction - hartreeExchangePotential) 0 = -2 ∧
    (interaction.mulVec response 0).re = -2 := by
  have hExchange := gorlingLevy_exchange energy interaction hartreeExchangePotential
    correlationPotential 0 6 coefficients
  have hGL2 := gorlingLevy_gl2 energy interaction hartreeExchangePotential correlationPotential 0
    ground_lt perturbation_hermitian coefficients
  have hResponse := gorlingLevy_gl2_eq_interaction_response energy interaction
    hartreeExchangePotential correlationPotential 0 ground_lt perturbation_hermitian coefficients
    density_fixed
  have hEnergy : quadraticShift energy (interaction - hartreeExchangePotential) 0 = -2 := by
    rw [← hGL2]
    norm_num [correlationPotential]
  refine ⟨?_, hEnergy, hResponse.symm.trans hEnergy⟩
  rw [hExchange]
  norm_num [interaction]

end Coelestis.DFT.Test
