import Coelestis.AMOPhysics.DiscreteGrossPitaevskiiGroundState
import Mathlib.Tactic.FinCases

/-!
# Finite-lattice Gross–Pitaevskii ground-state tests (AM-27)

For a two-site asymmetric trap with unit off-diagonal hopping and repulsive coupling two,
the normalized amplitude (3/5, 4/5) is stationary with multiplier zero. Its energy is
−337/625. The finite-lattice uniqueness theorem selects this particular positive state.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.Test

open scoped BigOperators

private def hopping (i j : Fin 2) : ℝ := if i = j then 0 else 1

private noncomputable def trap : Fin 2 → ℝ := ![46 / 75, -53 / 100]

private noncomputable def ground : Fin 2 → ℝ := ![3 / 5, 4 / 5]

private theorem hopping_symm (i j : Fin 2) : hopping i j = hopping j i := by
  fin_cases i <;> fin_cases j <;> simp [hopping]

private theorem hopping_nonneg (i j : Fin 2) : 0 ≤ hopping i j := by
  by_cases hij : i = j <;> simp [hopping, hij]

private theorem hopping_pos (i j : Fin 2) (hij : i ≠ j) : 0 < hopping i j := by
  simp [hopping, hij]

private theorem ground_pos (i : Fin 2) : 0 < ground i := by
  fin_cases i <;> norm_num [ground]

private theorem ground_mass : ∑ i, ground i ^ 2 = 1 := by
  norm_num [Fin.sum_univ_two, ground]

private theorem ground_stationary (i : Fin 2) :
    trap i * ground i - (∑ j, hopping i j * ground j) + 2 * ground i ^ 3 =
      0 * ground i := by
  fin_cases i <;> norm_num [Fin.sum_univ_two, ground, trap, hopping]

example : discreteGPEnergy trap hopping 2 ground = -(337 / 625 : ℝ) := by
  norm_num [discreteGPEnergy, Fin.sum_univ_two, trap, hopping, ground]

example : ∀ v : Fin 2 → ℝ, (∑ i, v i ^ 2) = 1 →
    discreteGPEnergy trap hopping 2 ground ≤ discreteGPEnergy trap hopping 2 v ∧
    (discreteGPEnergy trap hopping 2 v = discreteGPEnergy trap hopping 2 ground ↔
      v = ground ∨ v = -ground) := by
  obtain ⟨u, huPos, huMass, _, huMin⟩ :=
    discrete_gp_ground_state_unique trap hopping 2 hopping_symm hopping_nonneg
      hopping_pos (by norm_num)
  have hGround := discrete_gp_minimizer trap hopping 2 0 ground u hopping_symm
    hopping_nonneg hopping_pos (by norm_num) ground_pos
    (huMass.trans ground_mass.symm) ground_stationary
  have hEnergy := le_antisymm hGround.1 (huMin ground ground_mass).1
  have hGroundEq : ground = u :=
    ((huMin ground ground_mass).2.mp hEnergy).resolve_right (fun hNeg => by
      have hSite : ground 0 = -u 0 := congrFun hNeg 0
      linarith [ground_pos 0, huPos 0])
  simpa only [← hGroundEq] using huMin

end Coelestis.AMOPhysics.Test
