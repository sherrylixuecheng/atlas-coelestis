import CoelestisStatements.Plasma.GradShafranovEquilibriumBridgeAssembly
import CoelestisStatements.Plasma.GradShafranovNormalizedAxisResidual

/-!
# Normalized Grad–Shafranov compatibility through the geometric axis (PL-11)

For the squared-radius flux `ψ(R,Z) = ψ₀ + R² u(R²,Z)` and toroidal profile
`F(s) = (s - ψ₀) g(s)`, take C² `u`, C¹ `g` and pressure profile `p`, and
positive permeability. On the positive-radius part of an open Cartesian
region, require the lifted flux to be nonconstant on every contained ball.

Cartesian force balance on the entire region is then equivalent to vanishing
of the normalized residual at every point. Off the axis the equivalence
follows by dividing the usual scalar equation by `R²`. At an axis point,
continuity extends the equation along a horizontal ray inside the region.
In particular the normalized axis value given by
`gradShafranov_normalized_axis_residual_at_zero` vanishes. The profiles
are prescribed, and the result does not construct a boundary-value solution.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set
open scoped Topology

/-- Force balance throughout the open region is equivalent to the normalized
scalar equation throughout it, including on the geometric axis. -/
theorem gradShafranov_normalized_equilibrium_iff_on_open_region
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hNonflat : ∀ x ∈ Ω ∩ {x | 0 < cylRadius x}, ∀ ε > 0,
      Metric.ball x ε ⊆ Ω ∩ {x | 0 < cylRadius x} →
      ∃ y ∈ Metric.ball x ε,
        gsSquaredFlux ψ₀ u (cylRadius y, y 2) ≠ gsSquaredFlux ψ₀ u (cylRadius x, x 2)) :
    (∀ x ∈ Ω, ∀ i, crossProduct (μ⁻¹ • partialCurl3 (gsAxisRegularField ψ₀ u g) x)
      (gsAxisRegularField ψ₀ u g x) i =
      partialDeriv3 (fun y => p (ψ₀ + (gsSquaredCoords y).1 * u (gsSquaredCoords y))) x i) ↔
    (∀ x ∈ Ω, gsNormalizedAxisResidual ψ₀ μ u g p (gsSquaredCoords x) = 0) := by
  sorry

end Coelestis.Plasma
