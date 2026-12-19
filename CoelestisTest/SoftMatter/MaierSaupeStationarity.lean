import Coelestis.SoftMatter.MaierSaupeStationarity

/-! A one-node quadrature at a zero of P₂ has zero mean and stationary order parameter zero. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

private def unitWeight (_ : Unit) : ℝ := 1
private def zeroOrder (_ : Unit) : ℝ := 0

example : maierSaupeMean unitWeight zeroOrder 1 0 = 0 := by
  simp [maierSaupeMean, zeroOrder]

example : deriv (maierSaupeEnergy unitWeight zeroOrder 1) 0 = 0 := by
  apply (maierSaupe_stationary_iff unitWeight zeroOrder 1 0 (by simp [unitWeight])
    zero_lt_one).2
  simp [maierSaupeMean, zeroOrder]

end Coelestis.SoftMatter
