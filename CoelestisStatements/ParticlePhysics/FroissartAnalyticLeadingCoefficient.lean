import CoelestisStatements.ParticlePhysics.FroissartEllipseReconstruction
import CoelestisStatements.ParticlePhysics.FroissartLeadingCoefficient

/-!
# Reduced Froissart leading coefficients from analytic ellipse data (PP-61)

A Joukowski ellipse with radius at least `exp (κ / √s)` and an analytic
boundary modulus cap yield the partial-wave tail directly by reconstruction
and Legendre projection. If the radius-dependent geometric prefactor is
bounded by `s^N`, the modeled leading coefficient is `(N/κ)^2`. A plain
boundary cap `s^N` gives the coefficient `((N+1/2)/κ)^2` with this projection
estimate because the geometric denominator contributes a factor of order
`√s`. Energy-independent constants can be absorbed into arbitrary positive
slack in the leading coefficient.

The observable is the dimensionless weighted wave sum divided by
`s * (log s)^2`. Neither the physical cross-section normalization nor the
optimal analytic coefficient is asserted. The partial-wave unitarity cap is
assumed.
-/

set_option autoImplicit false
open Filter Metric Set
open scoped Topology

namespace Coelestis.ParticlePhysics

/-- The modeled leading coefficient from analytic data with a cap on the
full geometric prefactor. -/
theorem froissart_analytic_eventual_log_normalized_upper
    (f : ℝ → ℂ → ℂ) (R M : ℝ → ℝ) {N κ ε : ℝ}
    (hN : 0 ≤ N) (hκ : 0 < κ) (hε : 0 < ε)
    (hEllipse : ∀ᶠ s in atTop,
      Real.exp (κ / Real.sqrt s) ≤ R s ∧ 0 ≤ M s ∧
      AnalyticOnNhd ℂ (f s) (froissartJoukowski '' (closedBall (0 : ℂ) (R s) \ ball 0 1)) ∧
      (∀ z ∈ sphere (0 : ℂ) (R s), ‖f s (froissartJoukowski z)‖ ≤ M s) ∧
      2 * M s / (1 - (R s)⁻¹) ≤ Real.exp (N * Real.log s) ∧
      (∀ l, froissartLegendreProjection (fun x => (f s (x : ℂ)).re) l ∈ Icc 0 1)) :
    ∀ᶠ s in atTop,
      froissartReducedSum s (froissartLegendreProjection (fun x => (f s (x : ℂ)).re)) /
        Real.log s ^ 2 ≤ (N / κ + ε) ^ 2 := by
  sorry

/-- A polynomial boundary cap gives the reduced leading coefficient with
the half-power cost of the geometric prefactor made explicit. -/
theorem froissart_analytic_polynomial_eventual_log_normalized_upper
    (f : ℝ → ℂ → ℂ) (R : ℝ → ℝ) {N κ ε : ℝ}
    (hN : 0 ≤ N) (hκ : 0 < κ) (hε : 0 < ε)
    (hEllipse : ∀ᶠ s in atTop,
      Real.exp (κ / Real.sqrt s) ≤ R s ∧
      AnalyticOnNhd ℂ (f s) (froissartJoukowski '' (closedBall (0 : ℂ) (R s) \ ball 0 1)) ∧
      (∀ z ∈ sphere (0 : ℂ) (R s), ‖f s (froissartJoukowski z)‖ ≤ Real.exp (N * Real.log s)) ∧
      (∀ l, froissartLegendreProjection (fun x => (f s (x : ℂ)).re) l ∈ Icc 0 1)) :
    ∀ᶠ s in atTop,
      froissartReducedSum s (froissartLegendreProjection (fun x => (f s (x : ℂ)).re)) /
        Real.log s ^ 2 ≤ ((N + 1 / 2) / κ + ε) ^ 2 := by
  sorry

end Coelestis.ParticlePhysics
