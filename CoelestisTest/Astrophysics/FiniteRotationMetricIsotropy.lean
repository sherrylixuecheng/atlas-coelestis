import Coelestis.Astrophysics.FiniteRotationMetricIsotropy

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Matrix

private def metricSample : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 2, 2, 2]

example : metricSample 0 1 = 0 ∧ metricSample 2 2 = 2 := by
  simp [metricSample]

example : metricSample 0 0 = -1 := by simp [metricSample]

end Coelestis.Astrophysics
