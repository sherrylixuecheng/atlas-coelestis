import CoelestisTest.Surface.WulffPolygonVolume
import Coelestis.Surface.WulffCurveSharp

/-!
# Tests for SF-09 · Sharpness of the curve Wulff inequality

Wulff square `W = [-1, 1]²` (`polyT` of the round-8 tests: first vertex `(-1, -1)`, facet angles
`0, π/2, π, 3π/2`, sides `2`). Known answers:
* `σ(0) = 0`, `σ(1) = 1`, `∫₀¹ ρ = 1`;
* the polygon curve is at the vertex `(1, -1)` at `t = 1/4`;
* `|W| = 4`, `2A(γ_W) = 8`, `E_W(γ_W) = 8` (four sides of length `2`, each at distance `1`).

Non-vacuity: `0 ∈ interior W` (the open sup-norm unit ball lies in `W`), so SF-09.16 applies; as a
consequence every closed C¹ curve with `2A(γ) = 8` has `E_W(γ) ≥ 8`.
-/

set_option autoImplicit false

open Real Set MeasureTheory

namespace Coelestis.Surface.WulffCurveSharpTest

open Coelestis.Surface Coelestis.Surface.WulffPolygonVolumeTest

example : wulffStep 0 = 0 ∧ wulffStep 1 = 1 ∧ ∫ x in (0 : ℝ)..1, wulffBump x = 1 :=
  ⟨wpc_step_of_nonpos le_rfl, wpc_step_of_ge le_rfl, wpc_bump_int⟩

theorem polyT_verts :
    wulffPolyVerts (-1, -1) polyT = [(-1, -1), (1, -1), (1, 1), (-1, 1), (-1, -1)] := by
  simp [polyT, wulffPolyVerts, wulffPolyDir, cos_add_pi, sin_add_pi]
  norm_num

theorem sq_len : (wulffPolyEdgesY polyT).length = 4 := by
  simp [wulffPolyEdgesY, polyT]

example : wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT) (1 / 4) = (1, -1) := by
  unfold wulffPolyCurve
  rw [wpc_split (wulffPolyEdgesY polyT) ((wulffPolyEdgesY polyT).length * (1 / 4)) 0
    (by rw [sq_len]; norm_num) (by rw [sq_len]; norm_num) (by rw [sq_len]; norm_num), sq_len,
    show ((4 : ℕ) : ℝ) * (1 / 4) - ((0 : ℕ) : ℝ) = 1 by norm_num, wpc_step_of_ge le_rfl]
  simp [wulffPolyEdgesY, polyT, wulffPolyDir]
  norm_num

theorem sq_area_pos : 0 < wulffPolyShoelace (-1, -1) (wulffPolyEdgesY polyT) := by
  rw [polyT_area]; norm_num

theorem sq_vol : (volume (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT})).toReal = 4 := by
  rw [wulff_polygon_volume_eq (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum sq_area_pos, polyT_area]
  norm_num

theorem sq_curve_area : wulffCurveArea2 (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT)) = 8 := by
  rw [(wulff_curve_polygon_eq _ _ polyT_angles polyT_nonneg polyT_ysum sq_area_pos).2.2.2.2.1, sq_vol]
  norm_num

theorem sq_curve_energy : wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT})
    (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT)) = 8 := by
  rw [(wulff_curve_polygon_eq _ _ polyT_angles polyT_nonneg polyT_ysum sq_area_pos).2.2.2.2.2.1, sq_vol]
  norm_num

theorem sq_interior :
    (0 : ℝ × ℝ) ∈ interior (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}) := by
  have hconv := convex_convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}
  have hv : ∀ a b : ℝ, (a, b) ∈ [((-1 : ℝ), (-1 : ℝ)), (1, -1), (1, 1), (-1, 1), (-1, -1)] →
      (a, b) ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT} := by
    intro a b h
    apply subset_convexHull
    show (a, b) ∈ wulffPolyVerts (-1, -1) polyT
    rw [polyT_verts]
    exact h
  have hseg : ∀ p q : ℝ × ℝ, p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT} →
      q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT} → ∀ s : ℝ, |s| ≤ 1 →
      ((1 - s) / 2) • p + ((1 + s) / 2) • q ∈
        convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT} :=
    fun p q hp hq s hs => hconv hp hq (by linarith [(abs_le.mp hs).2])
      (by linarith [(abs_le.mp hs).1]) (by ring)
  have hsq : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      (x, y) ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT} := by
    intro x y hx hy
    have hb := hseg _ _ (hv (-1) (-1) (by simp)) (hv 1 (-1) (by simp)) x hx
    have ht := hseg _ _ (hv (-1) 1 (by simp)) (hv 1 1 (by simp)) x hx
    convert hseg _ _ hb ht y hy using 1
    ext <;> simp <;> ring
  refine interior_maximal (fun p hp => ?_) Metric.isOpen_ball (Metric.mem_ball_self one_pos)
  have hp' : ‖p‖ < 1 := by simpa using hp
  obtain ⟨x, y⟩ := p
  have h1 : ‖x‖ ≤ 1 := (norm_fst_le (x, y)).trans hp'.le
  have h2 : ‖y‖ ≤ 1 := (norm_snd_le (x, y)).trans hp'.le
  rw [Real.norm_eq_abs] at h1 h2
  exact hsq x y h1 h2

/-- Consequence of SF-09.16 (`k = 1`): a closed C¹ curve with `2A(γ) = 8` has `E_W(γ) ≥ 8`. -/
example (γ γ' : ℝ → ℝ × ℝ) (hc : ContinuousOn γ (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    (hcl : γ 0 = γ 1) (harea : wulffCurveArea2 γ = 8) :
    8 ≤ wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}) γ := by
  have h := (wulff_curve_polygon_isLeast (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum sq_area_pos
    sq_interior 1 zero_le_one).2 ⟨γ, γ', hc, hd, hγ', hcl, by rw [harea, sq_vol]; norm_num, rfl⟩
  rw [sq_vol] at h
  linarith

end Coelestis.Surface.WulffCurveSharpTest
