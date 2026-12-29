import Coelestis.Surface.WulffCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for SF-09 · Wulff inequality for closed C¹ curves

Known answers:
* the unit circle `circ t = (cos 2πt, sin 2πt)` has `HasDerivAt circ (circ' t) t` with
  `circ' t = 2π (−sin 2πt, cos 2πt)`, and `wulffCurveArea2 circ = 2π` (twice the area `π`);
* `h_W(ℓ d(ψ)) = ℓ h_W(n(ψ))` at `ℓ = 2` (`wulffSetSupportVec_smul_dir`).

Non-vacuity: every hypothesis of `wulff_curve_energy_sq` holds for the unit circle and the open
unit ball `W`, and the theorem applies.
-/

set_option autoImplicit false

open Real Set MeasureTheory

namespace Coelestis.Surface.WulffCurveTest

open Coelestis.Surface

/-- The unit circle, traversed once counterclockwise on `[0,1]`. -/
noncomputable def circ (t : ℝ) : ℝ × ℝ := (cos (2 * π * t), sin (2 * π * t))

/-- Its velocity. -/
noncomputable def circ' (t : ℝ) : ℝ × ℝ :=
  (-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π))

theorem circ_hasDerivAt (t : ℝ) : HasDerivAt circ (circ' t) t := by
  have h : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact h.cos.prodMk h.sin

theorem circ_area2 : wulffCurveArea2 circ = 2 * π := by
  unfold wulffCurveArea2
  have hpt : ∀ t, wulffPolyCross (circ t) (deriv circ t) = 2 * π := by
    intro t
    rw [(circ_hasDerivAt t).deriv]
    simp only [wulffPolyCross, circ, circ']
    linear_combination (2 * π) * sin_sq_add_cos_sq (2 * π * t)
  simp only [hpt]
  simp

example (W : Set (ℝ × ℝ)) (ψ : ℝ) :
    wulffSetSupportVec W ((2 : ℝ) • wulffPolyDir ψ) = 2 * wulffSetSupport W ψ :=
  wulffSetSupportVec_smul_dir W 2 ψ (by norm_num)

theorem circ_closed : circ 0 = circ 1 := by
  simp [circ]

/-- Non-vacuity: the unit circle against the open unit ball. -/
example :
    wulffCurveArea2 circ * (2 * (volume (Metric.ball (0 : ℝ × ℝ) 1)).toReal) ≤
      wulffCurveEnergy (Metric.ball (0 : ℝ × ℝ) 1) circ ^ 2 :=
  wulff_curve_energy_sq _ Metric.isBounded_ball
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self one_pos)
    circ circ' (fun t _ => (circ_hasDerivAt t).continuousAt.continuousWithinAt)
    (fun t _ => circ_hasDerivAt t)
    (by unfold circ'; fun_prop) circ_closed

end Coelestis.Surface.WulffCurveTest
