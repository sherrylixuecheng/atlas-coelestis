import Coelestis.Symmetry.RealCyclicOrthogonality

/-! # Tests: SY-02 (counterexample draft) · Character orthonormality over a field that is not algebraically closed

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.Symmetry

open Coelestis.Symmetry Matrix

/-- Known answer: the square of the generator is `[[−1, 1], [−1, 0]]`. -/
example : realRotationOrderThree * realRotationOrderThree = !![-1, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [realRotationOrderThree, Matrix.mul_apply, Fin.sum_univ_two]

/-- Known answer: the first basis vector is moved to the second one, so it is not an eigenvector. -/
example : realRotationOrderThree *ᵥ ![1, 0] = ![0, 1] := by
  funext i
  fin_cases i <;> norm_num [realRotationOrderThree, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end CoelestisTest.Symmetry
