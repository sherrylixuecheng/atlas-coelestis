import Coelestis.QuantumFieldTheory.UnruhRapidityFourierBalance

/-! QF-24 check at regulator π/2 and nonzero dimensionless frequency one.
The reflected spectrum has relative factor exp(−π). The midpoint value of
the full accelerated kernel is also checked directly. -/

open Complex Coelestis.QuantumFieldTheory

namespace CoelestisTest.QuantumFieldTheory

set_option autoImplicit false

example :
    unruhRapidityFourier 1 (-(Real.pi / 2)) =
      (Real.exp (-Real.pi) : ℂ) * unruhRapidityFourier (-1) (-(Real.pi / 2)) := by
  have h := unruh_rapidity_fourier_regulated_balance 1 (Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos])
  have hPhase : -(2 * Real.pi - 2 * (Real.pi / 2)) * 1 = -Real.pi := by ring
  rwa [hPhase] at h

example : unruhRapidityKernel (-(Real.pi : ℂ) * I) = -(1 / 4 : ℂ) := by
  have hExp : Complex.exp (-(Real.pi : ℂ) * I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  norm_num [unruhRapidityKernel, hExp]

end CoelestisTest.QuantumFieldTheory
