import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Orbit equation of equatorial Schwarzschild geodesics (GR-03)

Theory: in the equatorial plane of the Schwarzschild metric, in units G = c = 1, a
geodesic with conserved angular momentum `L` and energy `E` has the first integral
`(dr/dτ)² = E² − (1 − 2M/r)(κ + L²/r²)`, with `κ = 1` for timelike and `κ = 0` for null
geodesics, and `r² dφ/dτ = L`. Writing `u = 1/r` as a function of the angle `φ`, the
orbit satisfies the relativistic Binet equation `u'' + u = κ M / L² + 3 M u²`.

Setting and assumptions (all explicit hypotheses):
* `r φ : ℝ → ℝ` are the radial and angular coordinates along the affine parameter `τ`,
  with derivatives `dr`, `dφ` everywhere and `r τ > 0`;
* the conservation laws are hypotheses: `r² dφ = L` with `L ≠ 0`, and the first
  integral above with real parameters `M`, `E`, `κ` (the statement holds for every real
  `κ`; the physical cases are `κ = 1` and `κ = 0`, and `M > 0` is not needed);
* reparametrisation: the orbit is described by a function `u` of the angle with
  `u (φ τ) = 1 / r τ`, and `u`, `du` are differentiable everywhere with derivatives `du`,
  `ddu` (so `du (φ τ) = (d/dτ)(1/r) / (dφ/dτ)` by the chain rule).
The conclusion is pointwise at a parameter value `τ` with `dr τ ≠ 0`.

Version: pointwise orbit equation away from radial turning points, derived by
differentiating the first integral (rewritten in `u`) along the trajectory and dividing by
`2 (du/dφ) (dφ/dτ)`.

Not covered: radial turning points `dr = 0` (in particular circular orbits, where the
first integral alone does not imply the orbit equation); derivation of the first integral
and of `r² φ' = L` from the Schwarzschild metric and the geodesic equation; non-equatorial
motion; solving the orbit equation (perihelion advance, light deflection).

Catalogue parent: GR-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- Relativistic Binet equation `u'' + u = κ M / L² + 3 M u²` for `u = 1/r` as a function
of the angle, derived from the Schwarzschild first integral and angular momentum
conservation at a parameter value that is not a radial turning point. -/
theorem schwarzschild_orbit_equation (M L E κ : ℝ) (hL : L ≠ 0)
    (r φ dr dφ u du ddu : ℝ → ℝ)
    (hrPos : ∀ τ, 0 < r τ)
    (hr : ∀ τ, HasDerivAt r (dr τ) τ)
    (hφ : ∀ τ, HasDerivAt φ (dφ τ) τ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (ddu x) x)
    (hOrbit : ∀ τ, u (φ τ) = (r τ)⁻¹)
    (hAngular : ∀ τ, r τ ^ 2 * dφ τ = L)
    (hEnergy : ∀ τ, dr τ ^ 2 = E ^ 2 - (1 - 2 * M / r τ) * (κ + L ^ 2 / r τ ^ 2))
    (τ : ℝ) (hTurn : dr τ ≠ 0) :
    ddu (φ τ) + u (φ τ) = κ * M / L ^ 2 + 3 * M * u (φ τ) ^ 2 :=
  by
  sorry

/-- Null case `κ = 0`: the Schwarzschild photon orbit equation `u'' + u = 3 M u²`. -/
theorem schwarzschild_null_orbit_equation (M L E : ℝ) (hL : L ≠ 0)
    (r φ dr dφ u du ddu : ℝ → ℝ)
    (hrPos : ∀ τ, 0 < r τ)
    (hr : ∀ τ, HasDerivAt r (dr τ) τ)
    (hφ : ∀ τ, HasDerivAt φ (dφ τ) τ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (ddu x) x)
    (hOrbit : ∀ τ, u (φ τ) = (r τ)⁻¹)
    (hAngular : ∀ τ, r τ ^ 2 * dφ τ = L)
    (hEnergy : ∀ τ, dr τ ^ 2 = E ^ 2 - (1 - 2 * M / r τ) * (L ^ 2 / r τ ^ 2))
    (τ : ℝ) (hTurn : dr τ ≠ 0) :
    ddu (φ τ) + u (φ τ) = 3 * M * u (φ τ) ^ 2 :=
  by
  sorry

end Coelestis.GeneralRelativity
