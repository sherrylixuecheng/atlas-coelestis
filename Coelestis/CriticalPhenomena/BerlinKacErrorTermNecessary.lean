import Coelestis.CriticalPhenomena.BerlinKacHardSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# The finite-volume Laplace error of the spherical model is not zero (CP-55)

Theory: CP-55 compares the hard-sphere integral with the Gaussian saddle action.
Setting: two free spins, `lam = 0`, saddle multiplier `z = 1`.
Proved: the saddle hypotheses hold, the hard integral is `2π`, and the compared quantity is
`log 2 - 1`, which is not zero, so the estimate cannot be replaced by an equality.
Proof sketch: the sphere integral of one is the circumference of the unit circle.
Not covered: the growth of the error like `log N / 2` for `N` free spins (paper proof only).
Catalogue id: CP-55. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open MeasureTheory Metric Real

/-- The hard-sphere integral of two free spins is the circumference `2π`. -/
theorem berlinKacHardPartition_two_free :
    berlinKacHardPartition (fun _ : Fin 2 => (0 : ℝ)) = 2 * π := by
  have hArea : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (ball 0 1) = π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  simp [berlinKacHardPartition, berlinKacQuad, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace, hArea]

/-- Exact finite-volume error for two free spins at the saddle `z = 1`. -/
theorem berlinKac_two_spin_error :
    Real.log (berlinKacHardPartition (fun _ : Fin 2 => (0 : ℝ))) +
        ((Fintype.card (Fin 2) : ℝ)) / 2 * Real.log (Fintype.card (Fin 2)) -
      berlinKacGaussianAction (fun _ : Fin 2 => (0 : ℝ)) 1 = Real.log 2 - 1 := by
  rw [berlinKacHardPartition_two_free]
  simp only [berlinKacGaussianAction, Fintype.card_fin, Fin.sum_univ_two, sub_zero, div_one]
  push_cast
  ring

/-- CP-55 with the error bound replaced by zero is false, although the saddle equation and a
unit gap hold. -/
theorem berlinKac_zero_error_counterexample :
    (∑ i : Fin 2, ((1 : ℝ) - (fun _ : Fin 2 => (0 : ℝ)) i)⁻¹ = (Fintype.card (Fin 2) : ℝ)) ∧
      (∀ i : Fin 2, (1 : ℝ) ≤ 1 - (fun _ : Fin 2 => (0 : ℝ)) i) ∧
      Real.log (berlinKacHardPartition (fun _ : Fin 2 => (0 : ℝ))) +
          ((Fintype.card (Fin 2) : ℝ)) / 2 * Real.log (Fintype.card (Fin 2)) -
        berlinKacGaussianAction (fun _ : Fin 2 => (0 : ℝ)) 1 ≠ 0 := by
  refine ⟨by simp, fun _ => by simp, ?_⟩
  rw [berlinKac_two_spin_error]
  have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  linarith

end Coelestis.CriticalPhenomena
