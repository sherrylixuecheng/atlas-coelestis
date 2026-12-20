import Mathlib
set_option autoImplicit false
namespace Coelestis.Nonequilibrium
/-- A cross-multiplied thermodynamic uncertainty bound implies the usual ratio form
when the mean current and entropy production are positive. -/
theorem tur_ratio_of_cross_bound {μ V sigma : ℝ}
    (hμ : 0 < μ) (hsigma : 0 < sigma) (hcross : 2 * μ ^ 2 ≤ V * sigma) :
    2 / sigma ≤ V / μ ^ 2 := by
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  apply (div_le_div_iff₀ hsigma hμ2).2
  nlinarith
end Coelestis.Nonequilibrium
