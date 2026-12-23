import Coelestis.ClassicalMechanics.KAMNewtonResidual

/-! CM-14 witness for an affine equation with a nonzero Newton correction. -/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

example : ‖(0 : ℝ)‖ ≤ (0 : ℝ) * 1 ^ 2 * ‖(1 : ℝ)‖ ^ 2 := by
  exact kam_newton_residual_bound id (fun _ => ContinuousLinearMap.id ℝ ℝ)
    1 0 0 1 (by norm_num) (by norm_num)
    (fun z _ => (hasFDerivAt_id z)) (by simp) (by norm_num) (by norm_num)

end Coelestis.ClassicalMechanics

open Coelestis.ClassicalMechanics

-- Nonlinear f(x) = x² - 2 with one Newton step 1 ↦ 3/2: L = 2 (Lipschitz constant of
-- D z = 2z), B = 1/2; the theorem bounds the residual |f(3/2)| by L B² |f(1)|² = 1/2.
example : ‖((3 / 2 : ℝ) ^ 2 - 2)‖ ≤ 2 * (1 / 2) ^ 2 * ‖((1 : ℝ) ^ 2 - 2)‖ ^ 2 := by
  refine kam_newton_residual_bound (fun x : ℝ => x ^ 2 - 2)
    (fun z => (2 * z) • ContinuousLinearMap.id ℝ ℝ) 1 (3 / 2) 2 (1 / 2)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · intro z _
    have h := ((hasDerivAt_pow 2 z).sub_const 2).hasFDerivAt
    convert h using 1
    ext
    simp
  · intro z _
    rw [← sub_smul, norm_smul]
    calc ‖2 * z - 2 * 1‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ ‖2 * z - 2 * 1‖ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = 2 * ‖z - 1‖ := by
          rw [mul_one, show 2 * z - 2 * 1 = 2 * (z - 1) by ring, norm_mul]
          norm_num
  · norm_num
  · norm_num
