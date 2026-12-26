import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic

/-!
# Buchdahl's bound for nonincreasing mean density (AC-11)

AC-11 covers the constant-density interior. For a static perfect-fluid sphere with metric
`-f² dt² + dr²/(1 - 2m(r)/r) + r² dΩ²` in units `G = c = 1`, put `q(r) = m(r)/r³`, which is
`4π/3` times the mean density inside `r`. Isotropy of the pressure is the equation
`(√(1 - 2r²q) f'/r)' = f q' / √(1 - 2r²q)`. If `q' ≤ 0`, the lapse is positive up to the centre and
`f` joins the Schwarzschild exterior in value and first derivative at `R`, then `2M/R < 8/9`.
A nonincreasing density implies `q' ≤ 0`; positivity of the pressure is not used.

Setting: the isotropy equation, regularity and the matching at `R` are hypotheses. A density jump
at `R` is allowed, since only `q` and `√(1 - 2r²q) f'/r` need one-sided continuity there.
Proof sketch: `√(1 - 2r²q) f'/r ≥ M/R³`, so `f + ½√(1 - 2Mr²/R³)` is nondecreasing;
compare the centre with the surface.
Catalogue id: AC-11. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Astrophysics

/-- Buchdahl's bound. `q r = m(r)/r³`, so `2 * (R ^ 2 * q R)` is the surface compactness. -/
theorem buchdahl_bound {R : ℝ} (hR : 0 < R) {f f₁ q q₁ : ℝ → ℝ}
    (hNoHorizon : ∀ r ∈ Ioc 0 R, 0 < 1 - 2 * (r ^ 2 * q r))
    (hq : ∀ r ∈ Ioo 0 R, HasDerivAt q (q₁ r) r)
    (hMeanDensity : ∀ r ∈ Ioo 0 R, q₁ r ≤ 0)
    (hqCont : ContinuousOn q (Ioc 0 R))
    (hLapse : ∀ r ∈ Icc 0 R, 0 < f r)
    (hLapseCont : ContinuousOn f (Icc 0 R))
    (hLapseDeriv : ∀ r ∈ Ioo 0 R, HasDerivAt f (f₁ r) r)
    (hIsotropy : ∀ r ∈ Ioo 0 R,
      HasDerivAt (fun x => √(1 - 2 * (x ^ 2 * q x)) * f₁ x / x)
        (f r / √(1 - 2 * (r ^ 2 * q r)) * q₁ r) r)
    (hSlopeCont : ContinuousOn (fun x => √(1 - 2 * (x ^ 2 * q x)) * f₁ x / x) (Ioc 0 R))
    (hSurfaceValue : f R = √(1 - 2 * (R ^ 2 * q R)))
    (hSurfaceSlope : √(1 - 2 * (R ^ 2 * q R)) * f₁ R / R = q R) :
    2 * (R ^ 2 * q R) < 8 / 9 := by
  sorry

end Coelestis.Astrophysics
