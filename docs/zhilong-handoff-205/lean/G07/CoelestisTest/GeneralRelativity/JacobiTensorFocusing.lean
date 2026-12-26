import Coelestis.GeneralRelativity.JacobiTensorFocusing

/-!
# GR-18 · Tests

The flat converging sphere `A = (1 - s) 1` in dimension two meets every hypothesis
and focuses at `s = 1`.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- The converging flat congruence becomes singular by `s = 2/2`. -/
example : ∃ s ∈ Set.Ioc (0 : ℝ) ((2 : ℕ) / (-(-2 : ℝ))),
    (!![1 - s, 0; 0, 1 - s] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  refine jacobi_tensor_focal_point (A := fun s => !![1 - s, 0; 0, 1 - s])
    (B := fun _ => !![-1, 0; 0, -1]) (R := fun _ => 0) ?_ (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · have hOne : (!![1 - (0 : ℝ), 0; 0, 1 - 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simp only [hOne, inv_one, Matrix.mul_one, Matrix.trace_fin_two_of]
    norm_num
  · intro s _ i j
    have h := (hasDerivAt_id' s).const_sub 1
    fin_cases i <;> fin_cases j
    · simpa using h
    · simpa using hasDerivAt_const s (0 : ℝ)
    · simpa using hasDerivAt_const s (0 : ℝ)
    · simpa using h
  · intro s _ i j
    simpa using hasDerivAt_const s ((!![-1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j)
  · intro s _; simp
  · intro s _; simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · norm_num [Matrix.det_fin_two_of]

/-- Known answer: the rotating congruence has determinant `1/2` at `s = 1/2`. -/
example : (!![1 - 1 / 2, -(1 / 2); 1 / 2, 1 - 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 / 2 := by
  norm_num [Matrix.det_fin_two_of]

end CoelestisTest.GeneralRelativity
