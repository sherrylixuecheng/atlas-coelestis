import Coelestis.ParticlePhysics.FroissartEllipseChebyshev

section

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

example :
    ‖∮ z in C(0, 2), (0 : ℂ) / z^(3 + 1 : ℕ)‖ ≤ 0 := by
  simpa using froissart_laurent_contour (fun _ => 0) 2 0 (by norm_num)
    (by simp) 3

end Coelestis.ParticlePhysics

end

/-! # PP-23 · A bounded entire amplitude on the ellipse of radius two -/

section

set_option autoImplicit false
open Complex Metric Set

namespace Coelestis.ParticlePhysics

/-- The nonzero constant amplitude is admissible and the first normalized
angular mode is bounded by (1/2) at ellipse parameter (R=2). -/
example : ‖froissartAngularMode (fun _ => 1) 1‖ ≤ (1 / 2 : ℝ) := by
  have hAn : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ))
      (froissartJoukowski '' (closedBall (0 : ℂ) 2 \ ball 0 1)) :=
    fun _ _ => analyticAt_const
  have h := froissart_angular_mode_ellipse_bound (fun _ => 1) 2 1 (by norm_num)
    hAn (by intro z hz; simp) 1
  simpa using h

/-- A zero amplitude has zero Chebyshev coefficients at all indices. -/
example (n : ℕ) : froissartChebyshevMode (fun _ => 0) n = 0 := by
  simp [froissartChebyshevMode, froissartAngularMode]

end Coelestis.ParticlePhysics

end
