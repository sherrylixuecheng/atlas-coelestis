import CoelestisStatements.ParticlePhysics.FroissartEllipseReconstruction
import CoelestisStatements.ParticlePhysics.FroissartPartialWaves
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# PP-21 · Log-squared partial-wave bound from an analytic ellipse

At dimensionless squared energy `s ≥ 4`, take a complex amplitude whose real
boundary profile is the reduced absorptive profile. Assume analyticity near
the Joukowski image of the annulus and a boundary norm cap `s^N`, with outer
radius at least `exp(1/√s)`. Its Legendre projections then have an exponential
envelope with polynomial prefactor `s^(N+2)`. With a unit unitarity cap and
nonnegative partial waves, this gives the log-squared bound of PP-37 for the
weighted sum divided by `s`.

The physical scattering amplitude's analytic domain, the optical-theorem
normalization, the sharp prefactor and the Pomeranchuk theorem are separate
steps.
-/

set_option autoImplicit false
open Metric Set

namespace Coelestis.ParticlePhysics

/-- An energy-dependent Joukowski ellipse yields the exponential envelope of PP-37. -/
theorem froissart_analytic_ellipse_envelope (f : ℂ → ℂ) (R s : ℝ) (N : ℕ)
    (hs : 4 ≤ s) (hRadius : Real.exp (1 / Real.sqrt s) ≤ R)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ s ^ N)
    (hZero : froissartLegendreProjection (fun x => (f (x : ℂ)).re) 0 ≤ 1)
    (l : ℕ) :
    froissartLegendreProjection (fun x => (f (x : ℂ)).re) l ≤
      s ^ (N + 2) * Real.exp (-(l : ℝ) / Real.sqrt s) := by
  sorry

/-- Analyticity and the partial-wave unitarity cap imply reduced log-squared growth. -/
theorem froissart_analytic_ellipse_log_sq (f : ℂ → ℂ) (R s : ℝ) (N : ℕ)
    (hs : 4 ≤ s) (hRadius : Real.exp (1 / Real.sqrt s) ≤ R)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ s ^ N)
    (hUnit : ∀ l : ℕ, froissartLegendreProjection (fun x => (f (x : ℂ)).re) l ∈ Icc 0 1) :
    (∑' l : ℕ, (2 * (l : ℝ) + 1) * froissartLegendreProjection (fun x => (f (x : ℂ)).re) l) / s ≤
      ((N : ℝ) + 7) ^ 2 * Real.log s ^ 2 := by
  sorry

end Coelestis.ParticlePhysics
