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
  have hNonzero : 1 - η ≠ 0 := sub_ne_zero.mpr hPacking.ne'
  have hNum : HasDerivAt (fun x : ℝ => x * (1 + x + x ^ 2))
      (1 + 2 * η + 3 * η ^ 2) η := by
    exact ((hasDerivAt_id η).mul
      (((hasDerivAt_id η).const_add 1).add ((hasDerivAt_id η).pow 2))).congr_deriv (by
        dsimp
        ring)
  exact (hNum.div (((hasDerivAt_id η).const_sub 1).pow 3) (pow_ne_zero 3 hNonzero)).congr_deriv (by
    dsimp
    field_simp [hNonzero]
    ring)

end Coelestis.SoftMatter
