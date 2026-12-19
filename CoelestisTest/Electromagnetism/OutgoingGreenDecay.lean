import Coelestis.Electromagnetism.OutgoingGreenDecay

/-! Known-answer checks for `OutgoingGreenDecay`. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Matrix

example :
    ‖(![(0 : ℂ), 1, 0] : Fin 3 → ℂ) (1 : Fin 3)‖ ≤ (2 * 1 + 0) / ‖(1 : ℂ)‖ := by
  apply magnetic_bound_of_outgoing_residual
    ![(0 : ℂ), 0, 1] ![(1 : ℂ), 0, 0] _ 1 1 0 (by norm_num)
  · intro j; fin_cases j <;> simp
  · intro j; fin_cases j <;> simp
  · intro j; fin_cases j <;> simp [cross_apply, Pi.smul_apply, Pi.sub_apply]

end Coelestis.Electromagnetism
