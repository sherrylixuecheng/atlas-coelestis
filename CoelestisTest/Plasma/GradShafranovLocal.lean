import Coelestis.Plasma.GradShafranovLocal

set_option autoImplicit false

namespace Coelestis.Plasma

-- A regular point with toroidal current and nonzero vertical and radial flux gradients.
example : gradShafranovOperator 1 2 0 0 = -2 := by
  norm_num [gradShafranovOperator]

example : (-(-2 : ℝ) / 1 * 2 - 2 * 2 / 1 * 1 = 0 * 2) ∧
    (2 * (-3 : ℝ) / 1 * 1 - (-(-2 : ℝ) / 1) * (-3) = 0 * 3) := by
  have h := gradShafranov_iff_poloidal_balance 1 1 2 3 0 0 1 2 0
    (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hb := h.mpr (by norm_num [gradShafranovOperator])
  constructor
  · simpa [gradShafranovOperator] using hb.1
  · simpa [gradShafranovOperator] using hb.2

end Coelestis.Plasma
