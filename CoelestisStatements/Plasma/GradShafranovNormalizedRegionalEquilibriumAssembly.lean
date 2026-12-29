import CoelestisStatements.Plasma.GradShafranovEquilibriumBridgeAssembly
import CoelestisStatements.Plasma.GradShafranovNormalizedAxisResidual
import CoelestisStatements.Plasma.GradShafranovAxisCompatibilityAssembly

/-!
# PL-11 · Grad–Shafranov equilibrium through the geometric axis

For the regular squared-radius flux, Cartesian force balance on an open
region is equivalent to vanishing of the normalized scalar residual
on the entire region. At positive radius the classical residual is the
normalized residual times the radius squared. The normalized residual
is continuous, and positive-radius points approach every axis point
inside the open region. The resulting axial relation applies to
equilibria on an open region, with the off-axis nonflatness condition
and the regular squared-radius profiles retained.
See Grad and Rubin (1958), DOI 10.1016/0891-3919(58)90139-6.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set
open scoped Topology

/-- The explicit normalized scalar equation at an axis point of an open equilibrium region. -/
theorem gradShafranov_normalized_axis_equation_of_regional_balance
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hNonflat : ∀ x ∈ Ω ∩ {x | 0 < cylRadius x}, ∀ ε > 0,
      Metric.ball x ε ⊆ Ω ∩ {x | 0 < cylRadius x} →
      ∃ y ∈ Metric.ball x ε,
        gsSquaredFlux ψ₀ u (cylRadius y, y 2) ≠ gsSquaredFlux ψ₀ u (cylRadius x, x 2))
    (hBalance : (∀ x ∈ Ω, ∀ i, crossProduct (μ⁻¹ • partialCurl3 (gsAxisRegularField ψ₀ u g) x)
      (gsAxisRegularField ψ₀ u g x) i =
      partialDeriv3 (fun y => p (ψ₀ + (gsSquaredCoords y).1 * u (gsSquaredCoords y))) x i))
    (x : Fin 3 → ℝ) (hx : x ∈ Ω) (hAxis : cylRadius x = 0) :
    8 * fluxDerivR u (0, x 2) + fluxDerivZ (fluxDerivZ u) (0, x 2) +
      u (0, x 2) * (g ψ₀) ^ 2 + μ * deriv p ψ₀ = 0 := by
  sorry

end Coelestis.Plasma
