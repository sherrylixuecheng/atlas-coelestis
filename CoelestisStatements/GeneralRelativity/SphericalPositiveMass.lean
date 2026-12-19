import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Positive mass in a spherical areal coordinate (GR-44)

For a time-symmetric three-dimensional metric written as
`dr² / f(r) + r² dΩ²`, with `f > 0` on the positive radii, the Hawking mass
and scalar curvature are given by the radial formulas below. We use these
coordinate formulas directly. Differentiating the Hawking mass gives
`m'(r) = r² R(r) / 4`, so nonnegative curvature makes it nondecreasing.
A continuous radial coefficient at the centre gives `m(0) = 0`; a finite
limit at infinity then bounds every Hawking mass from above. A zero limit
forces the Euclidean radial coefficient everywhere on the positive ray.

This formalizes the radial identities and comparison in the no-boundary
case of Lee–Sormani (arXiv:1104.2657, §2). The geometric curvature calculation
and the identification of the radial limit with the geometric ADM flux
are outside this model, as are nonspherical and non-time-symmetric data.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Filter Set
open scoped Topology

/-- Hawking mass of a round sphere of areal radius `r` in dimension three. -/
noncomputable def arealHawkingMass (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * (1 - f r) / 2

/-- Coordinate scalar curvature for a positive areal radius and radial coefficient `f`. -/
noncomputable def arealScalarCurvature (f f' : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * (1 - f r - r * f' r) / r ^ 2

/-- The areal derivative of Hawking mass is radius squared times scalar curvature over four. -/
theorem arealHawkingMass_hasDerivAt {f f' : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hDeriv : HasDerivAt f (f' r) r) :
    HasDerivAt (arealHawkingMass f) (r ^ 2 * arealScalarCurvature f f' r / 4) r := by
  sorry

/-- For nonnegative radial scalar curvature the Hawking masses lie between zero and
their limit at infinity, which vanishes exactly when the positive-radius coefficient
is Euclidean. -/
theorem arealHawkingMass_bounds_and_rigidity {f f' : ℝ → ℝ} {M : ℝ}
    (hCentre : ContinuousWithinAt f (Ici 0) 0)
    (hDeriv : ∀ r > 0, HasDerivAt f (f' r) r)
    (hCurvature : ∀ r > 0, 0 ≤ arealScalarCurvature f f' r)
    (hLimit : Tendsto (arealHawkingMass f) atTop (𝓝 M)) :
    0 ≤ M ∧ (∀ r ≥ 0, 0 ≤ arealHawkingMass f r ∧ arealHawkingMass f r ≤ M) ∧
      (M = 0 ↔ ∀ r > 0, f r = 1) := by
  sorry

end Coelestis.GeneralRelativity
