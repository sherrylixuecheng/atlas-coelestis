import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# CP-16 · Constant-background Gaussian integration over finitely many shell modes

Use real normal-mode coordinates on a finite shell and a constant background `φ`.
The term quadratic in the fluctuation `χ` in `u (φ + χ)^4 / 24` is
`u * φ^2 * χ^2 / 4`. Its contribution to the quadratic stiffness is thus
`u * φ^2 / 2`. The two Gaussian integrals have stiffnesses `p_i^2 + r` at
zero background and `p_i^2 + r + u * φ^2 / 2` at background `φ`.
Both stiffnesses must be positive on the shell.

The integral factors into one-dimensional real Gaussian integrals. Taking the
negative logarithm of the ratio to the zero-background integral cancels the
Gaussian normalization constants and yields the finite shell log-determinant
contribution. This is the finite quadratic integration step underlying the
one-loop momentum-shell calculation (Täuber, arXiv:1112.1375, Eq. (30) and §2.5).
The shell mode decomposition, replacement of the mode sum by a continuum
radial integral, and control of the terms beyond quadratic order are outside
this result.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

/-- Lebesgue partition integral of finitely many independent real quadratic modes. -/
noncomputable def wilsonFisherGaussianPartition {ι : Type*} [Fintype ι]
    (stiffness : ι → ℝ) : ℝ :=
  ∫ x : ι → ℝ, Real.exp (-(∑ i, stiffness i / 2 * (x i) ^ 2))

/-- The constant-background shell contribution relative to zero background is half the
sum of logarithms of the stiffness ratios. -/
theorem wilsonFisher_gaussianShellLogRatio {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (r u φ : ℝ)
    (hZero : ∀ i, 0 < (p i) ^ 2 + r)
    (hBackground : ∀ i, 0 < (p i) ^ 2 + r + u * φ ^ 2 / 2) :
    -Real.log (wilsonFisherGaussianPartition (fun i => (p i) ^ 2 + r + u * φ ^ 2 / 2) /
        wilsonFisherGaussianPartition (fun i => (p i) ^ 2 + r)) =
      (1 / 2) * ∑ i, Real.log (((p i) ^ 2 + r + u * φ ^ 2 / 2) / ((p i) ^ 2 + r)) := by
  sorry

end Coelestis.CriticalPhenomena
