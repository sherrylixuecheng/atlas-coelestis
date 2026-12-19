import Mathlib

/-!
# PS-20 · Gaussian Helfrich energy for periodic conformal metrics

The metric exp(2u)(dx² + dy²) has conformal connection entries determined
by p = ∂ₓu and q = ∂ᵧu. The products of connection coefficients cancel in
the Gaussian curvature times the area density. On a rectangle whose
opposite sides are identified, periodic first derivatives make the two
remaining divergence integrals zero. This covers doubly periodic conformal
metrics on a rectangular torus. General surface charts and discrete
convergence are separate steps.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory Set

/-- The coordinate curvature component divided by the conformal metric factor. -/
noncomputable def helfrichConformalGaussian (u p q dp dq : ℝ) : ℝ :=
  (-dp - dq + ((-p) * p + q * q) - (q * q + (-p) * p)) / Real.exp (2 * u)

/-- The area-weighted curvature is the negative coordinate divergence. -/
theorem helfrich_conformal_gaussian_density (u p q dp dq : ℝ) :
    helfrichConformalGaussian u p q dp dq * Real.exp (2 * u) = -dp - dq := by
  sorry

/-- Periodic first partial derivatives have zero total Gaussian energy on the cell. -/
theorem helfrich_periodic_conformal_gaussian_energy
    (u p q dp dq : ℝ × ℝ → ℝ) (a b c d κbar : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hDp : Continuous dp) (hDq : Continuous dq)
    (hp : ∀ x y, HasDerivAt (fun s => p (s, y)) (dp (x, y)) x)
    (hq : ∀ x y, HasDerivAt (fun s => q (x, s)) (dq (x, y)) y)
    (hpPeriodic : ∀ y, p (b, y) = p (a, y))
    (hqPeriodic : ∀ x, q (x, d) = q (x, c)) :
    (∫ z, κbar * (helfrichConformalGaussian (u z) (p z) (q z) (dp z) (dq z) *
      Real.exp (2 * u z)) ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) = 0 := by
  sorry

end Coelestis.SoftMatter
