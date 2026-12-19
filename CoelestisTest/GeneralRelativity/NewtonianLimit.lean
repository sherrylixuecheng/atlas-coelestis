import Coelestis.GeneralRelativity.NewtonianLimit

/-!
# Tests for GR-06 · Newtonian limit of the Einstein equations

At the origin, take `Φ(x,y,z) = x²/2` and the diagonal perturbations
`h₀₀ = h₁₁ = h₂₂ = h₃₃ = −x²/4` in units with `c = 2` and `G = 1`.
The time-time Ricci curvature is 1/4, and the Einstein tensor has time-time
component 1/2 and all other components zero. Thus a positive dust density
`1/(4π)` satisfies all components of the linearized Einstein equations.
-/

namespace Coelestis.GeneralRelativity.Test

private def quadraticPotentialHessian : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

private noncomputable def quadraticMetricHessian (a b μ ν : Fin 4) : ℝ :=
  if a = 1 ∧ b = 1 ∧ μ = ν then -1 / 2 else 0

private theorem quadraticStatic (a μ ν : Fin 4) :
    quadraticMetricHessian 0 a μ ν = 0 ∧ quadraticMetricHessian a 0 μ ν = 0 := by
  norm_num [quadraticMetricHessian]

private theorem quadraticNormalization (i j : Fin 3) :
    quadraticMetricHessian i.succ j.succ 0 0 =
      -2 * quadraticPotentialHessian i j / (2 : ℝ) ^ 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [quadraticMetricHessian, quadraticPotentialHessian]

/-- Direct curvature evaluation for the quadratic metric perturbation. -/
example : linearizedRicci quadraticMetricHessian 0 0 = 1 / 4 := by
  norm_num [linearizedRicci, linearizedChristoffelDerivative, Fin.sum_univ_four, eta,
    Matrix.diagonal_apply, quadraticMetricHessian]

private theorem quadraticEinstein (μ ν : Fin 4) :
    linearizedEinstein quadraticMetricHessian μ ν =
      (8 * Real.pi * 1 / (2 : ℝ) ^ 4) * newtonianStressEnergy (1 / (4 * Real.pi)) 2 μ ν := by
  fin_cases μ <;> fin_cases ν <;>
    norm_num [linearizedEinstein, linearizedRicci, linearizedChristoffelDerivative,
      Fin.sum_univ_four, eta, Matrix.diagonal_apply, quadraticMetricHessian, newtonianStressEnergy]
  field_simp [Real.pi_ne_zero]
  ring

/-- The example has a nonzero source and obeys Poisson's equation. -/
example : 0 < (1 : ℝ) / (4 * Real.pi) ∧
    Matrix.trace quadraticPotentialHessian = 4 * Real.pi * 1 * (1 / (4 * Real.pi)) := by
  refine ⟨div_pos one_pos (mul_pos (by norm_num) Real.pi_pos), ?_⟩
  exact poisson_of_linearizedEinstein quadraticMetricHessian quadraticPotentialHessian 1 2
    (1 / (4 * Real.pi)) (by norm_num) quadraticStatic quadraticNormalization quadraticEinstein

end Coelestis.GeneralRelativity.Test
