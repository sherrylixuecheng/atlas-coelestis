import Coelestis.ContinuumMechanics.EulerVorticityStretching

/-! Tests for FL-07 (`EulerVorticityStretching`).

Known answers for the Cartesian curl, and a witness for
`euler_material_curl_stretching` at a non-degenerate traceless gradient
`A = !![1, -1, 0; 1, 1, 0; 0, 0, -2]` (a rotation about `z` with axial
compression), with `u = 0`, `H = 0`, `P = 0` and `∂ₜA = -(A A)`. Its vorticity is
`(0, 0, 2)` and the stretching term is `A ω = (0, 0, -4)`. -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics Matrix
open scoped Matrix BigOperators

example : cartesianCurl !![0, -1, 0; 1, 0, 0; 0, 0, 0] 2 = 2 := by
  norm_num [cartesianCurl]

private noncomputable def stretchA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 0; 1, 1, 0; 0, 0, -2]

/-- Known answer: the vorticity of `stretchA` is `(0, 0, 2)`. -/
example : cartesianCurl stretchA = ![0, 0, 2] := by
  funext i
  fin_cases i <;> norm_num [cartesianCurl, stretchA]

/-- Known answer: the stretching term `A ω` is `(0, 0, -4)`. -/
example : stretchA.mulVec ![0, 0, 2] = ![0, 0, -4] := by
  funext i
  fin_cases i <;> norm_num [stretchA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Witness: all hypotheses hold together for a traceless, non-symmetric gradient. -/
example :
    cartesianCurl (-(stretchA * stretchA) +
        Matrix.of (fun i j => ∑ k, (0 : Fin 3 → ℝ) k * (0 : Fin 3 → Fin 3 → Fin 3 → ℝ) i j k)) =
      stretchA.mulVec (cartesianCurl stretchA) :=
  euler_material_curl_stretching 0 stretchA (-(stretchA * stretchA)) 0 0
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun i j => by
      simp only [Pi.zero_apply, zero_mul, add_zero, Matrix.zero_apply, neg_zero,
        Matrix.neg_apply, Matrix.mul_apply]
      rw [neg_add_eq_zero]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _))
    (by norm_num [Matrix.trace, Fin.sum_univ_three, stretchA])

end CoelestisTest.ContinuumMechanics
