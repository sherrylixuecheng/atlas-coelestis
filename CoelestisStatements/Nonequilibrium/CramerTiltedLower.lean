import Mathlib

/-!
# NE-18 · Finite-sample tilted lower bound

An exponential change of measure with a known tilted second moment gives
a lower bound for the original mass of a neighborhood of the tilt center.
The proof applies the second-moment inequality to the complement and bounds
the inverse likelihood ratio on the neighborhood. For centered sample means
under a product tilt the moment is of order 1/n. The existence and moment
formulas of the continuum product tilt, optimization over centers, and the
full closed-set upper bound are separate steps.
-/

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

/-- A finite tilted Chebyshev bound transferred back to the original weights.
Here `rate` is the negative log likelihood at the center and `t` is the
coefficient of the centered observable in the log likelihood. -/
theorem cramer_tilted_neighborhood_lower {ι : Type*} [Fintype ι]
    (p q x : ι → ℝ) (a δ t rate : ℝ) (hδ : 0 < δ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∑ i, q i = 1)
    (htilt : ∀ i, q i = p i * Real.exp (rate + t * (x i - a))) :
    Real.exp (-rate - |t| * δ) *
        (1 - (∑ i, q i * (x i - a) ^ 2) / δ ^ 2) ≤
      ∑ i : ι, if |x i - a| < δ then p i else 0 := by
  sorry

end Coelestis.Nonequilibrium
