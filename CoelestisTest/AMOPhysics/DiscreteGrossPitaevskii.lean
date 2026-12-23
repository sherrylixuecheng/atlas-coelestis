import Coelestis.AMOPhysics.DiscreteGrossPitaevskii
import Mathlib.Tactic.FinCases

/-!
# Tests for AM-42

An asymmetric two-site trap has a normalized positive stationary state. Reversing the sign on one
site leaves its density fixed but raises the energy by the hopping penalty. The hand-checked
stationary state is fed to `discrete_gp_energy_gap`, whose gap formula reproduces the directly
computed excess `48/25`.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.Test

open scoped BigOperators

private def hopping (i j : Fin 2) : ℝ := if i = j then 0 else 1

private noncomputable def trap : Fin 2 → ℝ := ![46 / 75, -53 / 100]

private noncomputable def positiveState : Fin 2 → ℝ := ![3 / 5, 4 / 5]

private noncomputable def oppositeSigns : Fin 2 → ℝ := ![3 / 5, -4 / 5]

private theorem hopping_symm (i j : Fin 2) : hopping i j = hopping j i := by
  fin_cases i <;> fin_cases j <;> simp [hopping]

private theorem positiveState_pos (i : Fin 2) : 0 < positiveState i := by
  fin_cases i <;> norm_num [positiveState]

private theorem same_mass : (∑ i, oppositeSigns i ^ 2) = ∑ i, positiveState i ^ 2 := by
  norm_num [Fin.sum_univ_two, positiveState, oppositeSigns]

private theorem stationary (i : Fin 2) :
    trap i * positiveState i - (∑ j, hopping i j * positiveState j) +
      2 * positiveState i ^ 3 = 0 * positiveState i := by
  fin_cases i <;> norm_num [Fin.sum_univ_two, positiveState, trap, hopping]

-- Witness through the theorem: the gap formula evaluates to the hopping penalty `48/25`.
example :
    discreteGPEnergy trap hopping 2 oppositeSigns -
      discreteGPEnergy trap hopping 2 positiveState = 48 / 25 := by
  rw [discrete_gp_energy_gap trap hopping 2 0 positiveState oppositeSigns hopping_symm
    positiveState_pos same_mass stationary]
  norm_num [Fin.sum_univ_two, hopping, positiveState, oppositeSigns]

example :
    (∑ i, positiveState i ^ 2) = 1 ∧ (∀ i, 0 < positiveState i) ∧
      ∀ i, trap i * positiveState i - (∑ j, hopping i j * positiveState j) +
        2 * positiveState i ^ 3 = 0 * positiveState i := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two, positiveState]
  · intro i
    fin_cases i <;> norm_num [positiveState]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two, positiveState, trap, hopping]

example :
    discreteGPEnergy trap hopping 2 oppositeSigns -
      discreteGPEnergy trap hopping 2 positiveState = 48 / 25 := by
  norm_num [discreteGPEnergy, Fin.sum_univ_two, trap, hopping, positiveState, oppositeSigns]

end Coelestis.AMOPhysics.Test
