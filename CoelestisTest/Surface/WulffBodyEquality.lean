import CoelestisTest.Surface.WulffPolygonVolume
import Coelestis.Surface.WulffBodyEquality

/-!
# Tests for SF-09 · Equality case of the Lebesgue-area Wulff inequality

Wulff shape `[-1, 1]²` (closed unit ball of the sup norm, given as a set). Known answers:
* the `2 × 2` boundary walk attains equality (`8 · 8 = 8²`), so all hypotheses of
  `wulff_body_volume_energy_eq` hold together, and the theorem shows that the square is the convex
  hull of a finite vertex list;
* the `4 × 1` rectangle walk has shoelace sum `8` (same area as the square) and energy `10`, so the
  inequality is strict there (`64 < 100`): equality is not automatic.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffBodyEqualityTest

open Coelestis.Surface Coelestis.Surface.WulffConvexBodyTest Coelestis.Surface.WulffPolygonVolumeTest

theorem ball_compact : IsCompact unitBall := isCompact_closedBall 0 1

theorem sq_eq : wulffPolyShoelace (-1, -1) (wulffWalkEdges sqL) *
    (2 * (MeasureTheory.volume unitBall).toReal) = wulffWalkSetEnergy unitBall sqL ^ 2 := by
  rw [sq_area, ball_volume, sq_energy]; norm_num

/-- The equality case applied to the square: `[-1, 1]²` is the convex hull of finitely many points,
and the edge lengths of the walk are a positive multiple of those of the polygon. -/
example : ∃ (l : List (ℝ × ℝ)) (k : ℝ), unitBall = convexHull ℝ {u | u ∈ l} ∧ 0 < k := by
  obtain ⟨w, T, k, -, -, -, -, hW, -, -, hk, -⟩ :=
    wulff_body_volume_energy_eq unitBall ball_compact ball_int (-1, -1) sqL sqL_nonneg sq_closed
      (by rw [sq_area]; norm_num) sq_eq
  exact ⟨wulffPolyVerts w T, k, hW, hk⟩

/-- The `4 × 1` rectangle as a walk. -/
noncomputable def rectL : List (ℝ × ℝ) := [(0, 4), (π / 2, 1), (π, 4), (π / 2 + π, 1)]

theorem rect_area : wulffPolyShoelace (0, 0) (wulffWalkEdges rectL) = 8 := by
  simp [rectL, wulffWalkEdges, wulffWalkVec, wulffPolyShoelace, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

theorem rect_energy : wulffWalkSetEnergy unitBall rectL = 10 := by
  simp only [wulffWalkSetEnergy, rectL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ball_supp]
  simp [cos_add_pi, sin_add_pi]
  norm_num

/-- Strict inequality for the rectangle: `8 · (2 · 4) = 64 < 100 = 10²`. -/
example : wulffPolyShoelace (0, 0) (wulffWalkEdges rectL) *
    (2 * (MeasureTheory.volume unitBall).toReal) < wulffWalkSetEnergy unitBall rectL ^ 2 := by
  rw [rect_area, ball_volume, rect_energy]; norm_num

end Coelestis.Surface.WulffBodyEqualityTest
