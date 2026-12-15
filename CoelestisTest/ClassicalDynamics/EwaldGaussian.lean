import Coelestis.ClassicalDynamics.EwaldGaussian

/-! MD-09 regression cases on the unit periodic line. -/

open Complex
open Coelestis.ClassicalDynamics
open scoped BigOperators

-- Moving a Gaussian by half a cell reverses the first reciprocal mode.
example (a : ℝ) :
    gaussianMode a (1 / 2) 1 = - gaussianMode a 0 1 := by
  unfold gaussianMode
  push_cast
  have hPhase : 2 * (Real.pi : ℂ) * I * (1 : ℂ) * (1 / 2) =
      (Real.pi : ℂ) * I := by ring
  rw [hPhase, Complex.exp_add, Complex.exp_pi_mul_I]
  simp

-- Two opposite unit charges, located at 0 and 1/2, satisfy the neutrality premise.
example (a : ℝ) :
    (∑ i : Fin 2, (![1, -1] : Fin 2 → ℂ) i *
      gaussianMode a ((![0, 1 / 2] : Fin 2 → ℝ) i) 0) = 0 := by
  apply screenedGaussian_zeroMode
  simp [Fin.sum_univ_two]
