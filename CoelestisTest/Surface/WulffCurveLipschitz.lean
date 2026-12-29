import Coelestis.Surface.WulffCurveLipschitz

/-!
# Tests for SF-09 · Wulff inequality for closed Lipschitz curves

Test curve: the kinked segment `kink t = (|2t − 1|, 0)`, which runs from `(1,0)` to `(0,0)` and back.
It is Lipschitz (constant 2), closed on `[0,1]`, and not differentiable at `t = 1/2`, so it lies
outside the C¹ class of SF-09.15.

Known answers:
* `∫₀^{1/2} deriv kink = kink (1/2) − kink 0 = (−1, 0)` (the a.e. FTC `wcl_ftc`);
* `(deriv kink t).2 = 0` for every `t` (also at the kink, where `deriv` is `0`), so
  `wulffCurveArea2 kink = 0`.

Non-vacuity: every hypothesis of `wulff_curve_energy_sq_lipschitz` holds for `kink` and the open
unit ball `W`, and the theorem applies; likewise `wulff_curve_energy_sq_piecewise_C1` with
breakpoints `0, 1/2, 1` and piece velocities `(∓2, 0)`.
-/

set_option autoImplicit false

open Real NNReal Set MeasureTheory

namespace Coelestis.Surface.WulffCurveLipschitzTest

open Coelestis.Surface

/-- A closed Lipschitz curve with a corner at `t = 1/2`. -/
noncomputable def kink (t : ℝ) : ℝ × ℝ := (|2 * t - 1|, 0)

theorem kink_lip : LipschitzWith 2 kink := LipschitzWith.of_dist_le_mul fun x y => by
  simp only [kink, Prod.dist_eq, dist_self, Real.dist_eq, NNReal.coe_ofNat]
  rw [max_eq_left (abs_nonneg _)]
  calc |(|2 * x - 1|) - (|2 * y - 1|)| ≤ |(2 * x - 1) - (2 * y - 1)| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = 2 * |x - y| := by
        rw [show (2 * x - 1) - (2 * y - 1) = 2 * (x - y) by ring, abs_mul, abs_two]

theorem kink_closed : kink 0 = kink 1 := by norm_num [kink]

theorem kink_edge : ∫ s in (0 : ℝ)..1 / 2, deriv kink s = ((-1 : ℝ), (0 : ℝ)) := by
  rw [← wcl_ftc kink_lip.lipschitzOnWith 0 (1 / 2) le_rfl (by norm_num) (by norm_num)]
  norm_num [kink]

theorem kink_deriv_snd (t : ℝ) : (deriv kink t).2 = 0 := by
  by_cases hd : DifferentiableAt ℝ kink t
  · have h : HasDerivAt (fun x => (kink x).2) (deriv kink t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    have hc : HasDerivAt (fun x => (kink x).2) 0 t := by
      simpa [kink] using hasDerivAt_const t (0 : ℝ)
    rw [← h.deriv, hc.deriv]
  · rw [deriv_zero_of_not_differentiableAt hd]; rfl

theorem kink_area2 : wulffCurveArea2 kink = 0 := by
  unfold wulffCurveArea2
  have hpt : ∀ t, wulffPolyCross (kink t) (deriv kink t) = 0 := fun t => by
    simp only [wulffPolyCross, kink_deriv_snd]
    simp [kink]
  simp only [hpt]
  simp

/-- Non-vacuity: the kinked closed curve against the open unit ball. -/
example :
    wulffCurveArea2 kink * (2 * (volume (Metric.ball (0 : ℝ × ℝ) 1)).toReal) ≤
      wulffCurveEnergy (Metric.ball (0 : ℝ × ℝ) 1) kink ^ 2 :=
  wulff_curve_energy_sq_lipschitz _ Metric.isBounded_ball
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self one_pos)
    kink 2 kink_lip.lipschitzOnWith kink_closed

/-- Velocities of the two C¹ pieces of `kink` (on `[0,1/2]` and `[1/2,1]`). -/
noncomputable def kinkVel (i : ℕ) (_t : ℝ) : ℝ × ℝ := if i = 0 then (-2, 0) else (2, 0)

/-- Breakpoints `0, 1/2, 1`. -/
noncomputable def kinkBreak (i : ℕ) : ℝ := (i : ℝ) / 2

theorem kink_hasDerivAt_left {t : ℝ} (ht : t < 1 / 2) : HasDerivAt kink (-2, 0) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (1 : ℝ)
  refine (h1.prodMk (hasDerivAt_const t (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with x hx
  have hx' : 2 * x - 1 < 0 := by have := mem_Iio.1 hx; linarith
  simp only [kink, abs_of_neg hx']
  congr 1; ring

theorem kink_hasDerivAt_right {t : ℝ} (ht : 1 / 2 < t) : HasDerivAt kink (2, 0) t := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  refine (h1.prodMk (hasDerivAt_const t (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  have hx' : 0 < 2 * x - 1 := by have := mem_Ioi.1 hx; linarith
  simp only [kink, abs_of_pos hx']

/-- Non-vacuity of the piecewise C¹ corollary: `kink` with breakpoints `0, 1/2, 1`. -/
example :
    wulffCurveArea2 kink * (2 * (volume (Metric.ball (0 : ℝ × ℝ) 1)).toReal) ≤
      wulffCurveEnergy (Metric.ball (0 : ℝ × ℝ) 1) kink ^ 2 := by
  have hc : Continuous kink := kink_lip.continuous
  refine wulff_curve_energy_sq_piecewise_C1 _ Metric.isBounded_ball
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self one_pos)
    kink kinkVel 2 kinkBreak (by simp [kinkBreak]) (by norm_num [kinkBreak])
    (fun i _ => by simp only [kinkBreak]; push_cast; linarith)
    (fun i _ => hc.continuousOn) ?_ (fun i _ => continuousOn_const) kink_closed
  intro i hi t ht
  interval_cases i
  · simp only [kinkBreak, kinkVel] at ht ⊢
    norm_num at ht
    simpa using kink_hasDerivAt_left ht.2
  · simp only [kinkBreak, kinkVel] at ht ⊢
    norm_num at ht
    simpa using kink_hasDerivAt_right ht.1

end Coelestis.Surface.WulffCurveLipschitzTest
