import Coelestis.QuantumFieldTheory.UnruhAcceleratedTwoPointStrip

/-! QF-24 · At the midpoint of the strip the denominator is nonzero and
the kernel value is −1/4. The regulator identity holds for unit rapidity
separation with the midpoint regulator. -/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

example : unruhRapidityKernel (-((Real.pi : ℂ) * Complex.I)) = -1 / 4 := by
  rw [unruhRapidityKernel, Complex.exp_neg_pi_mul_I]
  norm_num

example :
    unruhRapidityKernel (1 - (2 * (Real.pi : ℂ) - Real.pi) * Complex.I) =
      unruhRapidityKernel (-1 - (Real.pi : ℂ) * Complex.I) := by
  simpa only [Complex.ofReal_one] using
    unruh_accelerated_reversed_regulator 1 Real.pi Real.pi_pos (by linarith [Real.pi_pos])

end Coelestis.QuantumFieldTheory
