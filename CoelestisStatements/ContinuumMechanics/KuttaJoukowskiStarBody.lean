import CoelestisStatements.ContinuumMechanics.KuttaJoukowski
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Pressure lift on a smooth star-shaped body (FL-12)

The body is bounded by a positive, twice continuously differentiable periodic radial
profile about the origin, parametrized counterclockwise with one turn on `[0,1]`.
The given complex velocity is holomorphic in the strict exterior and has a continuous
trace on its closure. The streamline and Bernoulli conditions apply on the surface.
Radial interpolation to a larger circle takes the open strip into the exterior.
The integral of the closed form `W² dz` is preserved, so the existing far-field
calculation gives zero pressure drag and lift `−ρ U Γ` for counterclockwise-positive
circulation. The result concerns the force for a supplied steady potential flow.
-/

set_option autoImplicit false

open Asymptotics Bornology Complex MeasureTheory Set
open scoped Topology

namespace Coelestis.ContinuumMechanics

/-- The counterclockwise polar boundary with one turn in unit parameter time. -/
noncomputable def starBodyCurve (r : ℝ → ℝ) (t : ℝ) : ℂ :=
  circleMap 0 (r t) (2 * Real.pi * t)

/-- Points strictly beyond the radial body surface along a ray. -/
noncomputable def starBodyExterior (r : ℝ → ℝ) : Set ℂ :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ d : ℝ, r t < d ∧ z = circleMap 0 d (2 * Real.pi * t)}

/-- A holomorphic contour integrand with a continuous boundary trace has the same
integral on the polar body boundary as on any strictly enclosing circle. -/
theorem star_body_contour_eq_circle (r : ℝ → ℝ) (R : ℝ) (F : ℂ → ℂ)
    (hSmooth : ContDiff ℝ 2 r) (hPeriodic : Function.Periodic r 1)
    (hEncloses : ∀ t ∈ Icc (0 : ℝ) 1, r t < R)
    (hDiff : DifferentiableOn ℂ F (starBodyExterior r))
    (hContinuous : ContinuousOn F (closure (starBodyExterior r))) :
    (∫ t in (0 : ℝ)..1, F (starBodyCurve r t) * deriv (starBodyCurve r) t) =
      ∮ z in C(0, R), F z := by
  sorry

/-- The actual pressure force on the smooth star-shaped body is `F_x+iF_y = −iρUΓ`
with counterclockwise-positive circulation. Analyticity is needed in the exterior;
continuity on its closure suffices at the body surface. -/
theorem star_body_kutta_joukowski_pressure_force
    (r : ℝ → ℝ) (R ρ U Γ pInf : ℝ) (W : ℂ → ℂ) (p : ℂ → ℝ)
    (hPositive : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r t)
    (hSmooth : ContDiff ℝ 2 r) (hPeriodic : Function.Periodic r 1)
    (hEncloses : ∀ t ∈ Icc (0 : ℝ) 1, r t < R)
    (hDiff : DifferentiableOn ℂ W (starBodyExterior r))
    (hContinuous : ContinuousOn W (closure (starBodyExterior r)))
    (hTail : (fun z => W z - (U + Γ / (2 * Real.pi * Complex.I * z))) =O[cobounded ℂ]
      fun z => (z ^ 2)⁻¹)
    (hStream : ∀ t ∈ Icc (0 : ℝ) 1,
      (W (starBodyCurve r t) * deriv (starBodyCurve r) t).im = 0)
    (hBernoulli : ∀ t ∈ Icc (0 : ℝ) 1,
      p (starBodyCurve r t) = pInf + ρ / 2 * (U ^ 2 - ‖W (starBodyCurve r t)‖ ^ 2)) :
    pressureForceOnContour p (starBodyCurve r) (deriv (starBodyCurve r)) 0 1 =
      -Complex.I * (ρ * U * Γ) := by
  sorry

end Coelestis.ContinuumMechanics
