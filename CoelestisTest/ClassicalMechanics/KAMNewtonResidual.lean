import Coelestis.ClassicalMechanics.KAMNewtonResidual

/-! CM-14 witness for an affine equation with a nonzero Newton correction. -/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

example : ‖(0 : ℝ)‖ ≤ (0 : ℝ) * 1 ^ 2 * ‖(1 : ℝ)‖ ^ 2 := by
  exact kam_newton_residual_bound id (fun _ => ContinuousLinearMap.id ℝ ℝ)
    1 0 0 1 (by norm_num) (by norm_num)
    (fun z _ => (hasFDerivAt_id z)) (by simp) (by norm_num) (by norm_num)

end Coelestis.ClassicalMechanics
