import Coelestis.Astrophysics.FiniteRotationMetricIsotropy

/-! AC-23 tests: the finite-rotation isotropy theorem applied to a concrete FLRW block. -/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Matrix

/-- A pointwise FLRW block with lapse `-1` and spatial scale factor squared `2`. -/
private def metricSample : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 2, 2, 2]

example : metricSample 0 1 = 0 ∧ metricSample 2 2 = 2 := by
  simp [metricSample]

example : metricSample 0 0 = -1 := by simp [metricSample]

/-- The half-turn about the first spatial axis fixes the sample block. -/
private lemma metricSample_Rx :
    let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, -1, -1]
    D * metricSample * D = metricSample := by
  show diagonal (![1, 1, -1, -1] : Fin 4 → ℝ) * diagonal ![-1, 2, 2, 2] *
      diagonal ![1, 1, -1, -1] = diagonal ![-1, 2, 2, 2]
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> norm_num

/-- The half-turn about the second spatial axis fixes the sample block. -/
private lemma metricSample_Ry :
    let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, -1]
    D * metricSample * D = metricSample := by
  show diagonal (![1, -1, 1, -1] : Fin 4 → ℝ) * diagonal ![-1, 2, 2, 2] *
      diagonal ![1, -1, 1, -1] = diagonal ![-1, 2, 2, 2]
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> norm_num

/-- The cyclic spatial rotation fixes the sample block. -/
private lemma metricSample_cycle (i j : Fin 4) :
    metricSample (![0, 2, 3, 1] i) (![0, 2, 3, 1] j) = metricSample i j := by
  fin_cases i <;> fin_cases j <;> simp [metricSample, diagonal_apply] <;> norm_num

/-- Non-vacuity witness: every hypothesis of `finite_rotation_metric_isotropy` holds for the
concrete block, and the conclusion is the expected diagonal FLRW shape. -/
example : metricSample = diagonal ![-1, 2, 2, 2] := by
  have hShape := finite_rotation_metric_isotropy metricSample metricSample_Rx metricSample_Ry
    metricSample_cycle
  rw [hShape]
  simp [metricSample]

/-- Known answer from the theorem: the hypotheses force every mixed time–space entry to vanish. -/
example (g : Matrix (Fin 4) (Fin 4) ℝ)
    (hRx : let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, -1, -1]; D * g * D = g)
    (hRy : let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, -1]; D * g * D = g)
    (hCycle : ∀ i j : Fin 4, g (![0, 2, 3, 1] i) (![0, 2, 3, 1] j) = g i j) :
    g 0 1 = 0 ∧ g 3 3 = g 1 1 := by
  have hShape := finite_rotation_metric_isotropy g hRx hRy hCycle
  constructor
  · rw [hShape]; simp
  · rw [hShape]; simp

end Coelestis.Astrophysics
