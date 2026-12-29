import CoelestisStatements.GeneralRelativity.KillingOrbits
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# GR-49 · Null geodesics and the Schwarzschild photon-sphere barrier

In units `G = c = 1`, an equatorial exterior null geodesic has conserved Killing energy
and angular momentum. The peak of the null radial potential is at `r = 3M`. The exact
potential deficit factors as a square in `r - 3M` times a positive coefficient.

Below the peak an exterior ray starting outside the sphere remains outside. Above the peak
the radial derivative never vanishes. At the critical energy, an exponential comparison for
the squared radial distance from the sphere prevents arrival in finite affine parameter.
The comparisons apply on a supplied compact affine segment.

Catalogue id: GR-49. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set

namespace Coelestis.GeneralRelativity

/-- The global null effective-potential deficit from its photon-sphere value. -/
theorem schwarzschild_null_potential_peak_deficit (M L r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    L ^ 2 / (27 * M ^ 2) - schwarzschildVeff M 0 L r =
      L ^ 2 * (r - 3 * M) ^ 2 * (r + 6 * M) / (27 * M ^ 2 * r ^ 3) := by
  sorry

/-- Energy thresholds and the finite-affine-time critical barrier for actual exterior
equatorial null geodesics with positive angular momentum. -/
theorem schwarzschild_null_photon_sphere_affine_barrier {M τ₀ τ₁ : ℝ}
    (hM : 0 < M) (hInterval : τ₀ < τ₁) (q v a : ℝ → Fin 4 → ℝ)
    (hExterior : ∀ τ ∈ Icc τ₀ τ₁, q τ ∈ Lightlike.schU M)
    (hVelocity : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt q (v τ) τ)
    (hAccel : ∀ τ ∈ Icc τ₀ τ₁, ∀ j, HasDerivAt (fun s => v s j) (a τ j) τ)
    (hGeodesic : ∀ τ ∈ Icc τ₀ τ₁,
      IsLoweredGeodesicAt (Lightlike.schMetric M) (q τ) (v τ) (a τ))
    (hEquator : ∀ τ ∈ Icc τ₀ τ₁, q τ 2 = π / 2)
    (hNull : ∀ τ ∈ Icc τ₀ τ₁, ∑ i, ∑ j, Lightlike.schMetric M (q τ) i j * v τ i * v τ j = 0)
    (hL : 0 < schwarzschildAngularMomentum (q τ₀) (v τ₀)) :
    let E := schwarzschildEnergy M (q τ₀) (v τ₀)
    let L := schwarzschildAngularMomentum (q τ₀) (v τ₀)
    let peak := L ^ 2 / (27 * M ^ 2)
    let C := 1 + L ^ 2 / (27 * M ^ 4)
    (E ^ 2 < peak → 3 * M < q τ₀ 1 → ∀ τ ∈ Icc τ₀ τ₁, 3 * M < q τ 1) ∧
    (peak < E ^ 2 → ∀ τ ∈ Icc τ₀ τ₁, v τ 1 ≠ 0) ∧
    (E ^ 2 = peak →
      (∀ τ ∈ Icc τ₀ τ₁, (q τ₀ 1 - 3 * M) ^ 2 ≤
        Real.exp (2 * C * (τ - τ₀)) * (q τ 1 - 3 * M) ^ 2) ∧
      (3 * M < q τ₀ 1 → ∀ τ ∈ Icc τ₀ τ₁, 3 * M < q τ 1)) := by
  sorry

end Coelestis.GeneralRelativity
