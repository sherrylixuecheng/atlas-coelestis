import Coelestis.QuantumFieldTheory.ScalarBubblePhaseSpace

/-! QF-32 · An equal-mass shell above threshold gives the expected cut mass. -/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

example : cutkoskyTwoBodyShell 3 3 10 4 5 5 := by
  norm_num [cutkoskyTwoBodyShell]

example : twoBodyCutAngularIntegral 4 5 5
    (deriv (fun r : ℝ => Real.sqrt (r ^ 2 + 3 ^ 2) + Real.sqrt (r ^ 2 + 3 ^ 2) - 10) 4) =
      1 / (10 * Real.pi) := by
  rw [two_body_cut_angular_integral 3 3 10 4 5 5
    (by norm_num [cutkoskyTwoBodyShell]) (by norm_num)]
  ring

end Coelestis.QuantumFieldTheory
