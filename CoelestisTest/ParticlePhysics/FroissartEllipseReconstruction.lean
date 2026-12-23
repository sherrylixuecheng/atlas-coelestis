import Coelestis.ParticlePhysics.FroissartEllipseReconstruction

/-! # PP-21 · Nonzero constant profile reconstructed on the interval -/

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

/-! Non-constant amplitude f(w) = w, whose Chebyshev series has a nonzero n = 1 term. -/

private theorem identity_analytic :
    AnalyticOnNhd ℂ (fun w : ℂ => w)
      (froissartJoukowski '' (closedBall (0 : ℂ) 2 \ ball 0 1)) :=
  fun _ _ => analyticAt_id

/-- On |z| = 2 the Joukowski image has modulus at most (2 + 1/2)/2 = 5/4. -/
private theorem identity_cap (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 2) :
    ‖froissartJoukowski z‖ ≤ (5 / 4 : ℝ) := by
  have hz2 : ‖z‖ = 2 := mem_sphere_zero_iff_norm.mp hz
  have hAdd := norm_add_le z z⁻¹
  rw [norm_inv, hz2] at hAdd
  rw [froissartJoukowski, norm_div]
  norm_num
  linarith

/-- At the interior point x = 1/2 the series reconstructs the value 1/2 of the
non-constant profile. -/
example : (∑' n : ℕ, froissartChebyshevMode (fun w => w) n * (T ℝ (n : ℤ)).eval (1 / 2)) =
    1 / 2 := by
  have hx : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h := froissart_chebyshev_reconstruction_of_ellipse (fun w => w) 2 (5 / 4)
    (by norm_num) (by norm_num) identity_analytic identity_cap (1 / 2) hx
  rw [← h]
  norm_num

/-- The Legendre projection of the profile x ↦ x at l = 1 obeys the ellipse bound
2 · (5/4) · (1/2) / (1 − 1/2) = 5/2. -/
example : |froissartLegendreProjection (fun x => x) 1| ≤ 5 / 2 := by
  have h := froissart_projection_of_analytic_ellipse (fun w => w) 2 (5 / 4)
    (by norm_num) (by norm_num) identity_analytic identity_cap 1 (by norm_num)
  norm_num at h
  exact h

end Coelestis.ParticlePhysics
