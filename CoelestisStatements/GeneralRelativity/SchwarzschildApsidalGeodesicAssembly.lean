import CoelestisStatements.GeneralRelativity.SchwarzschildBinet
import Stoodfast.Fields.Astrophysics.Relativity

/-!
# GR-03 · A bound eccentric Schwarzschild geodesic through its apsides

Units are (G=c=1). In the equatorial Schwarzschild exterior, take a positive mass,
semi-latus rectum and angular momentum, with eccentricity strictly between zero and one.
The bound (2M(3+e)<p) separates the two apsides from the third radial root. The angular
momentum is tied to the apsides by the displayed Binet coefficient relation.

The Binet orbit's positive reciprocal radius gives a global proper-time clock. Its inverse
reparametrizes the orbit, and the conserved Killing energy determines the coordinate time.
The resulting curve satisfies the full lowered geodesic equation with unit timelike speed,
including at each radial turning point. The first return to apoapsis has the angular advance
given by the exact pinned integral. The angle is lifted to the real line.
For fixed eccentricity, the pinned `precession_weak_field` limit gives the leading
advance `6πM/p` as `2M/p → 0⁺`. The equality below retains the finite-parameter integral.

Catalogue id: GR-03, using GR-49, GR-61 and GR-62. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set Filter Topology intervalIntegral

namespace Coelestis.GeneralRelativity

/-- A future-directed, proper-time timelike exterior geodesic with successive apsides and the
exact excess of its first apsidal angle over (2π). -/
theorem schwarzschild_eccentric_timelike_geodesic_apsidal_advance
    (M p e L : ℝ) (hM : 0 < M) (hp : 0 < p) (he : 0 < e) (heOne : e < 1) (hL : 0 < L)
    (hStable : 2 * M * (3 + e) < p)
    (hCoefficient : M / L ^ 2 = (p - (3 + e ^ 2) * M) / p ^ 2) :
    ∃ (q v a : ℝ → Fin 4 → ℝ) (τperi τapo : ℝ),
      0 < τperi ∧ τperi < τapo ∧
      (∀ τ, q τ ∈ Lightlike.schU M) ∧
      (∀ τ, HasDerivAt q (v τ) τ) ∧
      (∀ τ j, HasDerivAt (fun s => v s j) (a τ j) τ) ∧
      (∀ τ, IsLoweredGeodesicAt (Lightlike.schMetric M) (q τ) (v τ) (a τ)) ∧
      (∀ τ, ∑ i, ∑ j, Lightlike.schMetric M (q τ) i j * v τ i * v τ j = -1) ∧
      (∀ τ, 0 < v τ 0 ∧ q τ 2 = π / 2 ∧ schwarzschildAngularMomentum (q τ) (v τ) = L) ∧
      q 0 3 = 0 ∧ q 0 1 = p / (1 - e) ∧ q τperi 1 = p / (1 + e) ∧
      q τapo 1 = q 0 1 ∧ (∀ τ ∈ Ioo 0 τapo, q τ 1 < q 0 1) ∧
      v 0 1 = 0 ∧ v τperi 1 = 0 ∧ v τapo 1 = 0 ∧
      q τapo 3 - 2 * π = Stoodfast.Fields.Astrophysics.precessionS e (2 * M / p) := by
  sorry

end Coelestis.GeneralRelativity
