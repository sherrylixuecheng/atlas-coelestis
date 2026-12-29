import CoelestisStatements.GeneralRelativity.SchwarzschildDeflectionBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Strong-field divergence of the Schwarzschild deflection integral

The existing angular quadrature for a Schwarzschild null orbit is considered
on the scattering side of the photon sphere: the dimensionless closest-approach
parameter `ε = M/r₀` tends upward to `1/3`. The estimate is a logarithmic
lower bound for that exact integral, obtained by bounding the radicand near the
turning endpoint. It proves left divergence of the quadrature. Constructing
the corresponding global scattering geodesic or finding the sharp asymptotic
constant is outside the scope of these statements.

Catalogue: GR-03.
-/

open Filter MeasureTheory Real Set
open scoped Interval Topology

noncomputable section

namespace Coelestis.GeneralRelativity

/-- An explicit logarithmic lower bound as the turning radius approaches the
photon sphere from above, with `δ = 1 - 3 ε`. -/
theorem schwarzschild_deflection_strong_lower {ε : ℝ}
    (hNear : 1 / 4 ≤ ε) (hOuter : ε < 1 / 3) :
    -(log (1 - 3 * ε)) / 2 - log 2 - π ≤ schwarzschildDeflection ε := by
  sorry

/-- The exact Schwarzschild angular quadrature diverges on approach to the
photon-sphere parameter from the scattering side. -/
theorem schwarzschild_deflection_tendsto_photon_sphere :
    Tendsto schwarzschildDeflection (𝓝[<] (1 / 3 : ℝ)) atTop := by
  sorry

end Coelestis.GeneralRelativity
