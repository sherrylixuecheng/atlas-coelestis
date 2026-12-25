import CoelestisStatements.ParticlePhysics.FroissartEllipseChebyshev
import Mathlib.Analysis.Fourier.AddCircle

/-!
# PP-21 · Chebyshev reconstruction from ellipse analyticity

A complex amplitude analytic near the Joukowski image of the closed annulus
has a continuous cosine pullback on the circle. Its nonnegative Fourier
modes agree with the angular contour modes. Reflection identifies the
negative modes, so the geometric estimate implies absolute summability of
the full Fourier series. Pair opposite frequencies and take the real part
to reconstruct the absorptive profile by its Chebyshev series. The resulting
Legendre decay is conditional on the ellipse analyticity and boundary cap.
A field-theoretic proof of those inputs, the sharp cross-section coefficient,
and the Pomeranchuk theorem remain beyond this statement.
-/

set_option autoImplicit false
open Complex Function Metric Set
open Polynomial.Chebyshev

namespace Coelestis.ParticlePhysics

local instance instFactZeroLtTwoPiFroissart : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Ellipse analyticity and a finite contour cap determine the convergent
Chebyshev series of the real profile on the physical interval. -/
theorem froissart_chebyshev_reconstruction_of_ellipse
    (f : ℂ → ℂ) (R M : ℝ) (hR : 1 < R) (hM : 0 ≤ M)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ M)
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    (f (x : ℂ)).re = ∑' n : ℕ, froissartChebyshevMode f n * (T ℝ (n : ℤ)).eval x := by
  sorry

/-- The real profile of the analytic amplitude itself satisfies the
geometric Legendre bound. The series identity is obtained by reconstruction. -/
theorem froissart_projection_of_analytic_ellipse
    (f : ℂ → ℂ) (R M : ℝ) (hR : 1 < R) (hM : 0 ≤ M)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ M)
    (l : ℕ) (hl : 0 < l) :
    |froissartLegendreProjection (fun x => (f (x : ℂ)).re) l| ≤
      (2 * M) * (R⁻¹) ^ l / (1 - R⁻¹) := by
  sorry

end Coelestis.ParticlePhysics
