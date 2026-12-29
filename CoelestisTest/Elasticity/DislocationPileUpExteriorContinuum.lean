import Coelestis.Elasticity.DislocationPileUpExteriorContinuum

/-!
# EA-13 · Known exterior shear at finite and continuum scaled distances

The unit-drive, one-mobile equilibrium has separation one. Its stress at
scaled distance one is `11/3`, while the continuum profile at scaled
distance `4/3` is twice the applied shear.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

private def samplePositions : Fin 2 → ℝ := ![0, 1]

private theorem sampleEquilibrium (i : Fin 2) (hi : i ≠ 0) :
    discretePileUpDrive samplePositions 1 1 i = 0 := by
  fin_cases i
  · exact (hi rfl).elim
  · unfold discretePileUpDrive
    rw [Fin.sum_univ_two]
    norm_num [samplePositions]

example : StrictMono samplePositions ∧
    (∀ i : Fin 2, i ≠ 0 → discretePileUpDrive samplePositions 1 1 i = 0) ∧
    discretePileUpExteriorStress samplePositions 1 1 ((1 : ℝ) / 2) / 1 = 11 / 3 := by
  refine ⟨?_, sampleEquilibrium, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [samplePositions]
  · unfold discretePileUpExteriorStress
    rw [Fin.sum_univ_two]
    norm_num [samplePositions]

example : 1 + 2 * pileUpContinuumTest (fun u => ((4 : ℝ) / 3 + max u 0)⁻¹) = 2 := by
  rw [pileUp_continuum_exterior_kernel _ (by norm_num),
    show (1 : ℝ) + 4 / (4 / 3) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end Coelestis.Elasticity
