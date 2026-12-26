import Coelestis.QuantumDynamics.WeightedCommutatorMoments

/-!
# Tests for QD-25 · the commutation hypothesis is needed

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics

open Coelestis.QuantumDynamics

open Matrix

/-- Without `D H = H D` the first moment is nonzero for a symmetric `B`. -/
example : weightedMoment (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    !![0, -Complex.I; Complex.I, 0] !![1, 1; 1, 0] 1 = -2 * Complex.I := by
  simp [weightedMoment, commutatorMap, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  try ring

/-- Commuting weight and Hamiltonian: the first moment vanishes for a nonsymmetric `B`. -/
example (B : Matrix (Fin 2) (Fin 2) ℂ) : weightedMoment 1 !![1, 0; 0, 2] B 1 = 0 :=
  weightedMoment_odd_eq_zero (by simp) B odd_one

end CoelestisTest.QuantumDynamics
