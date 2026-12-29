import CoelestisStatements.Plasma.GradShafranovCriticalLimit

/-!
# Grad–Shafranov equivalence on an open positive-radius region (PL-112)

On an open Cartesian region off the axis, suppose the lifted flux
`x ↦ ψ (cylRadius x, x 2)` is nonconstant on every ball contained in the region.
Then meridionally regular points are dense in the region: if both meridional
derivatives vanish on a ball, the lifted differential vanishes there and the
mean-value inequality makes the lifted flux constant on the ball.

For C² flux and prescribed C¹ toroidal and pressure profiles, regional
Cartesian force balance implies the scalar equation by continuity from the
regular points. Conversely, the scalar equation gives force balance at regular
points, and force balance holds pointwise at critical points independently of
the scalar equation. Neither profile construction nor the geometric axis is
covered.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set

/-- Meridionally regular points are dense in an open positive-radius region
whose lifted flux has no locally constant patch. -/
theorem gradShafranov_regular_points_dense
    (ψ : ℝ × ℝ → ℝ) (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hψ : Differentiable ℝ ψ) (hRadius : ∀ x ∈ Ω, 0 < cylRadius x)
    (hNonflat : ∀ x ∈ Ω, ∀ ε > 0, Metric.ball x ε ⊆ Ω →
      ∃ y ∈ Metric.ball x ε, ψ (cylRadius y, y 2) ≠ ψ (cylRadius x, x 2)) :
    Ω ⊆ closure {x ∈ Ω |
      fluxDerivR ψ (cylRadius x, x 2) ≠ 0 ∨ fluxDerivZ ψ (cylRadius x, x 2) ≠ 0} := by
  sorry

/-- Regional equivalence of actual Cartesian force balance and the scalar
Grad–Shafranov equation, including at degenerate flux critical points. -/
theorem gradShafranov_cartesian_iff_on_open_region
    (ψ : ℝ × ℝ → ℝ) (F p : ℝ → ℝ) (μ : ℝ)
    (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hψ : ContDiff ℝ 2 ψ) (hF : ContDiff ℝ 1 F) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hRadius : ∀ x ∈ Ω, 0 < cylRadius x)
    (hNonflat : ∀ x ∈ Ω, ∀ ε > 0, Metric.ball x ε ⊆ Ω →
      ∃ y ∈ Metric.ball x ε, ψ (cylRadius y, y 2) ≠ ψ (cylRadius x, x 2)) :
    (∀ x ∈ Ω, ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) x)
      (axisymField ψ F x) i = partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x i) ↔
    (∀ x ∈ Ω, gradShafranovResidual ψ F p μ (cylRadius x, x 2) = 0) := by
  sorry

end Coelestis.Plasma
