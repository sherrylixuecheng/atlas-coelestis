import Mathlib

/-!
# QF-26 · Regulated transverse energy of a separated plate mode

The radial transverse-momentum integral at one normal mode can be
expressed in the frequency coordinate, where its density is ω².
The exponential regulator gives an explicit primitive and cutoff
formula in that coordinate. This leaves mode quantization,
the sum/integral subtraction, and the perfect-conductor limit open.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- The energy integral in the radial frequency coordinate, with finite cutoff. -/
theorem casimir_regulated_frequency_integral (τ a b : ℝ) (hτ : τ ≠ 0) :
    (∫ x in a..b, x^2 * Real.exp (-τ * x)) =
      Real.exp (-τ * a) * (a^2 / τ + 2 * a / τ^2 + 2 / τ^3) -
      Real.exp (-τ * b) * (b^2 / τ + 2 * b / τ^2 + 2 / τ^3) := by
  sorry

end Coelestis.QuantumFieldTheory
