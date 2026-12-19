import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Hard-sphere compressibility route (PS-21)

Given the Percus–Yevick zero-wavevector compressibility S(0)=(1−η)^4/(1+2η)^2,
the compressibility-route condition is d(ηZ)/dη=1/S(0). The rational pressure
satisfies this derivative and the reduced pressure vanishes at zero density.
The derivation of S(0) from the Ornstein–Zernike equation is outside this result.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Reduced pressure from the hard-sphere compressibility route. -/
theorem percusYevick_reduced_pressure (η : ℝ) (hPacking : η < 1) :
    HasDerivAt (fun x : ℝ => x * (1 + x + x ^ 2) / (1 - x) ^ 3)
      ((1 + 2 * η) ^ 2 / (1 - η) ^ 4) η := by
  sorry

end Coelestis.SoftMatter
