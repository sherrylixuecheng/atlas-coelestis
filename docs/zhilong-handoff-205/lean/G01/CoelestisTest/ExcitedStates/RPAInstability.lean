import Coelestis.ExcitedStates.RPAInstability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # ES-03: one excitation; the working form gives `√4 (4 + 2·3) √4 = 40`. -/

set_option autoImplicit false

namespace CoelestisTest.ExcitedStates

open Coelestis.ExcitedStates Matrix

example (ω : ℝ) (v : Fin 1 ⊕ Fin 1 → ℝ)
    (h : QM.ManyBody.rpaMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) (-1) *ᵥ v = ω • v) : v = 0 :=
  rpa_unstable_no_real_eigenvalue ω v h

example : QM.ManyBody.rpaMatrix ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (-((1 / 2 : ℝ) • 1)) ≠ 0 := rpa_marginal_ne_zero

example : QM.ManyBody.casidaMatrix (diagonal (fun _ : Fin 1 => (4 : ℝ)) + diagonal fun _ => 3)
    (diagonal fun _ => 3) 0 0 = 40 := by
  rw [casidaMatrix_diagonal_add _ (fun _ => by norm_num)]
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [h, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply_eq, smul_eq_mul]
  norm_num

end CoelestisTest.ExcitedStates
