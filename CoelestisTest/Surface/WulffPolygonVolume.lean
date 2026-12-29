import CoelestisTest.Surface.WulffConvexBody
import Coelestis.Surface.WulffPolygonVolume

/-!
# Tests for SF-09 · Lebesgue area of a convex polygon and the Lebesgue-area Wulff inequality

Known answers:
* the `2 × 2` square polygon (facet angles `0, π/2, π, 3π/2`, lengths `2`, first vertex `(-1, -1)`)
  satisfies the hypotheses, and the polygon bound gives Lebesgue measure `≤ 4` for its vertex hull
  (its true area is `4`);
* the Wulff shape `[-1, 1]²` (sup-norm closed unit ball, from the round-7 tests) has Lebesgue
  measure `4`; with its own boundary walk (shoelace `8`, energy `8`) both sides of the
  Lebesgue-area Wulff inequality equal `64`, and the theorem applies.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffPolygonVolumeTest

open Coelestis.Surface Coelestis.Surface.WulffConvexBodyTest

/-- The square of side `2` as a polygon (both length slots `2`). -/
noncomputable def polyT : List (ℝ × ℝ × ℝ) :=
  [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2), (π / 2 + π, 2, 2)]

theorem polyT_angles : WulffPolyAngles (polyT.map Prod.fst) := by
  simp only [polyT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem polyT_ysum : wulffPolyYSum polyT = 0 := by
  simp [polyT, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem polyT_nonneg : ∀ t ∈ polyT, 0 ≤ t.2.2 := by
  intro t ht
  simp only [polyT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

theorem polyT_area : wulffPolyShoelace (-1, -1) (wulffPolyEdgesY polyT) = 8 := by
  simp [polyT, wulffPolyEdgesY, wulffPolyShoelace, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

/-- The polygon bound for the square: Lebesgue measure of its vertex hull at most `4`. -/
example : MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}) ≤
    ENNReal.ofReal 4 := by
  have h := wulff_polygon_volume_le (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    (by rw [polyT_area]; norm_num)
  rw [polyT_area] at h
  norm_num at h
  exact h

/-- Lebesgue measure of `[-1, 1]²` is `4`. -/
theorem ball_volume : (MeasureTheory.volume unitBall).toReal = 4 := by
  rw [unitBall, show (0 : ℝ × ℝ) = (0, 0) from rfl, ← closedBall_prod_same,
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_closedBall, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem sqL_nonneg : ∀ e ∈ sqL, 0 ≤ e.2 := by
  intro e he
  simp only [sqL, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> norm_num

/-- Both sides equal `64` for `[-1, 1]²` and its boundary walk (equality case). -/
example : wulffPolyShoelace (-1, -1) (wulffWalkEdges sqL) *
    (2 * (MeasureTheory.volume unitBall).toReal) = wulffWalkSetEnergy unitBall sqL ^ 2 := by
  rw [sq_area, ball_volume, sq_energy]; norm_num

/-- The Lebesgue-area Wulff inequality applied to `[-1, 1]²` and its boundary walk. -/
example : wulffPolyShoelace (-1, -1) (wulffWalkEdges sqL) *
    (2 * (MeasureTheory.volume unitBall).toReal) ≤ wulffWalkSetEnergy unitBall sqL ^ 2 :=
  wulff_body_volume_energy_sq unitBall ball_bdd ball_int (-1, -1) sqL sqL_nonneg sq_closed

end Coelestis.Surface.WulffPolygonVolumeTest
