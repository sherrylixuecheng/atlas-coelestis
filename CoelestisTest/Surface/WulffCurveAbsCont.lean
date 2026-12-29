import CoelestisTest.Surface.WulffCurveSharp
import CoelestisTest.Surface.WulffCurveLipschitz
import Coelestis.Surface.WulffCurveAbsCont

/-!
# Tests for SF-09 · Wulff inequality for closed absolutely continuous curves

Test curve beyond the Lipschitz class: `cusp t = (∫₀ᵗ ψ, 0)` with `ψ(s) = s^(−1/2) − 2`, which is
integrable on `[0,1]` with `∫₀¹ ψ = 2 − 2 = 0`; so `cusp` is closed and its first coordinate is
absolutely continuous (an indefinite integral), while its velocity is unbounded near `0`.

Known answers:
* `∫₀¹ ψ = 0` (`psi_int`), hence `cusp 0 = cusp 1 = (0, 0)`;
* the inscribed polygons of the round-15 test curve `kink` lie on the `x`-axis, so their shoelace
  sums vanish: `wulffCurveMeshArea2 kink n = 0`;
* `kink` has absolutely continuous coordinates (`wca_absCont_of_lipschitz`).

Non-vacuity: SF-09.17 applies to `cusp` and the open unit ball. The equality hypothesis of `wulff_curve_eq_mesh`
holds with `A(γ) > 0` for the Wulff square curve of round 14 (`W = [-1,1]²`, `2A = 8`, `E_W = 8`),
whose coordinates are absolutely continuous (it is C¹, hence Lipschitz); `wulff_curve_eq_mesh` then applies.
-/

set_option autoImplicit false

open Real NNReal Set MeasureTheory Filter Topology

namespace Coelestis.Surface.WulffCurveAbsContTest

open Coelestis.Surface Coelestis.Surface.WulffPolygonVolumeTest
  Coelestis.Surface.WulffCurveSharpTest Coelestis.Surface.WulffCurveLipschitzTest

/-- `ψ(s) = s^(−1/2) − 2`: integrable on `[0,1]`, unbounded near `0`. -/
noncomputable def psi (s : ℝ) : ℝ := s ^ (-(1 / 2) : ℝ) - 2

/-- Closed curve with an absolutely continuous, non-Lipschitz first coordinate. -/
noncomputable def cusp (t : ℝ) : ℝ × ℝ := (∫ s in (0 : ℝ)..t, psi s, 0)

theorem psi_ii : IntervalIntegrable psi volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).sub intervalIntegrable_const

theorem psi_int : ∫ s in (0 : ℝ)..1, psi s = 0 := by
  unfold psi
  rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    intervalIntegrable_const, integral_rpow (Or.inl (by norm_num)),
    show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), Real.one_rpow,
    intervalIntegral.integral_const]
  norm_num

theorem cusp_ac1 : AbsolutelyContinuousOnInterval (fun t => (cusp t).1) 0 1 :=
  psi_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)

theorem cusp_ac2 : AbsolutelyContinuousOnInterval (fun t => (cusp t).2) 0 1 :=
  (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval

theorem cusp_closed : cusp 0 = cusp 1 := by
  simp [cusp, psi_int]

/-- Non-vacuity of SF-09.17 beyond Lipschitz curves: `cusp` against the open unit ball. -/
example :
    wulffCurveArea2 cusp * (2 * (volume (Metric.ball (0 : ℝ × ℝ) 1)).toReal) ≤
      wulffCurveEnergy (Metric.ball (0 : ℝ × ℝ) 1) cusp ^ 2 :=
  wulff_curve_energy_sq_absCont _ Metric.isBounded_ball
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self one_pos)
    cusp cusp_ac1 cusp_ac2 cusp_closed

/-- Known answer: inscribed polygons of `kink` have zero shoelace sum. -/
example (n : ℕ) : wulffCurveMeshArea2 kink n = 0 := by
  simp [wulffCurveMeshArea2, wulffPolyCross, kink]

/-- Round 15's test curve has absolutely continuous coordinates. -/
example : AbsolutelyContinuousOnInterval (fun t => (kink t).1) 0 1 :=
  (wca_absCont_of_lipschitz kink_lip.lipschitzOnWith).1

/-- Non-vacuity of `wulff_curve_eq_mesh` with positive area: the Wulff square curve attains equality, so its
inscribed polygons have vanishing Jensen defect and polygonal Wulff deficit. -/
example :
    Tendsto (fun n => wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT})
        (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT)) -
      wulffCurveMeshEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT})
        (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT)) n) atTop (𝓝 0) := by
  obtain ⟨hc, hd, hv, hcl, -, -, heq⟩ :=
    wulff_curve_polygon_eq (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum sq_area_pos
  obtain ⟨K, hK⟩ := wcl_lipschitzOn_of_C1 _ _ hc hd hv
  have hac := wca_absCont_of_lipschitz hK
  have hbdd : Bornology.IsBounded (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}) :=
    ((List.finite_toSet _).isCompact_convexHull ℝ).isBounded
  exact (wulff_curve_eq_mesh _ hbdd sq_interior _ hac.1 hac.2 hcl heq).1

end Coelestis.Surface.WulffCurveAbsContTest
