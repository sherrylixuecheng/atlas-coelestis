import Coelestis.ParticlePhysics.FroissartEllipseReconstruction

/-! # PP-23 · Nonzero constant profile reconstructed on the interval -/

set_option autoImplicit false
open Complex Metric Set
open Polynomial.Chebyshev

namespace Coelestis.ParticlePhysics

private theorem constant_analytic :
    AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ))
      (froissartJoukowski '' (closedBall (0 : ℂ) 2 \ ball 0 1)) :=
  fun _ _ => analyticAt_const

private theorem constant_cap (z : ℂ) (_ : z ∈ sphere (0 : ℂ) 2) :
    ‖(1 : ℂ)‖ ≤ (1 : ℝ) := by simp

/-- At the boundary point (x=1) every Chebyshev polynomial is one.
The reconstructed coefficient sum is the original constant amplitude. -/
example : (∑' n : ℕ, froissartChebyshevMode (fun _ => 1) n) = 1 := by
  have hx : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h := froissart_chebyshev_reconstruction_of_ellipse (fun _ => 1) 2 1
    (by norm_num) zero_le_one constant_analytic constant_cap 1 hx
  simpa [T_eval_one] using h.symm

/-- The ellipse-to-Legendre estimate applies to the same nonzero
amplitude without a supplied series identity. -/
example : |froissartLegendreProjection (fun _ => 1) 2| ≤ 1 := by
  have h := froissart_projection_of_analytic_ellipse (fun _ => 1) 2 1
    (by norm_num) zero_le_one constant_analytic constant_cap 2 (by norm_num)
  norm_num at h
  exact h

end Coelestis.ParticlePhysics
