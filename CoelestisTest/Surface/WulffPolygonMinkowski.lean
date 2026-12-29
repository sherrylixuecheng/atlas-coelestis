import Coelestis.Surface.WulffPolygonMinkowski

/-!
# Tests for SF-09 · Wulff inequality for convex polygons

The Wulff polygon is the square `[-1, 1]²` (edge lengths `2`, directions `0, π/2, π, 3π/2`).
The competitor is the `4 × 1` rectangle, which has the same area `4`. Known answers: twice the
areas are `8` and `8`, the support numbers of the square from the vertex `(-1, -1)` are all `1`,
the competitor's crystalline energy is `10`, and the energy of the square is `8`. The general
theorems then give the comparison `8 ≤ 10`, so the hypotheses hold together.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffPolygonMinkowskiTest

open Coelestis.Surface

/-- Competitor `4 × 1` rectangle (`x`) and Wulff square of side `2` (`y`). -/
noncomputable def rectT : List (ℝ × ℝ × ℝ) :=
  [(0, 4, 2), (π / 2, 1, 2), (π, 4, 2), (π / 2 + π, 1, 2)]

theorem rect_angles : WulffPolyAngles (rectT.map Prod.fst) := by
  simp only [rectT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem rect_xsum : wulffPolyXSum rectT = 0 := by
  simp [rectT, wulffPolyXSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem rect_ysum : wulffPolyYSum rectT = 0 := by
  simp [rectT, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem rect_area : wulffPolyShoelace (0, 0) (wulffPolyEdgesX rectT) = 8 := by
  simp [rectT, wulffPolyShoelace, wulffPolyEdgesX, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

theorem square_area : wulffPolyShoelace (-1, -1) (wulffPolyEdgesY rectT) = 8 := by
  simp [rectT, wulffPolyShoelace, wulffPolyEdgesY, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

theorem square_support : wulffPolySupport (-1, -1) rectT = [1, 1, 1, 1] := by
  simp [rectT, wulffPolySupport, wulffPolyDir, wulffPolyCross, cos_add_pi, sin_add_pi]
  norm_num

theorem rect_energy : wulffPolyEnergy (-1, -1) rectT = 10 := by
  rw [wulffPolyEnergy, square_support]
  simp [rectT]
  norm_num

theorem square_energy : wulffPolyEnergy (-1, -1) (wulffPolyDiagY rectT) = 8 := by
  simp [rectT, wulffPolyEnergy, wulffPolyDiagY, wulffPolySupport, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

/-- The energy identity `E = B(x, y)` and the shoelace identity agree on the example. -/
example : wulffPolyEnergy (-1, -1) rectT = wulffPolyMixed rectT :=
  wulffPolyEnergy_eq_mixed (-1, -1) rectT rect_xsum rect_ysum

example : wulffPolyMixed (wulffPolyDiagX rectT) = 8 := by
  rw [← wulffPolyShoelace_eq_mixed (0, 0) rectT rect_xsum, rect_area]

/-- `E² ≥ (2A(P)) (2A(W))`: here `64 ≤ 100`. -/
example : (8 : ℝ) * 8 ≤ 10 ^ 2 := by
  have h := wulff_polygon_energy_sq (0, 0) (-1, -1) (-1, -1) rectT rect_angles rect_xsum rect_ysum
    (by rw [square_area]; norm_num)
  rwa [rect_area, square_area, rect_energy] at h

/-- Equal areas: the Wulff square's energy `8` is at most the rectangle's `10`. -/
example : wulffPolyEnergy (-1, -1) (wulffPolyDiagY rectT) ≤ wulffPolyEnergy (-1, -1) rectT :=
  wulff_polygon_minimizes (0, 0) (-1, -1) (-1, -1) rectT rect_angles rect_xsum rect_ysum
    (by rw [square_area]; norm_num) (by rw [rect_area, square_area])
    (by intro t ht; simp [rectT] at ht; rcases ht with h | h | h | h <;> subst h <;> norm_num)
    (by rw [square_support]; intro g hg; simp at hg; rw [hg]; norm_num)

theorem square_xsum : wulffPolyXSum (wulffPolyDiagY rectT) = 0 := by
  simp [rectT, wulffPolyDiagY, wulffPolyXSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem square_ysum : wulffPolyYSum (wulffPolyDiagY rectT) = 0 := by
  simp [rectT, wulffPolyDiagY, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

/-- Minkowski's inequality for the two polygons. -/
example : wulffPolyMixed (wulffPolyDiagX rectT) * wulffPolyMixed (wulffPolyDiagY rectT) ≤
    wulffPolyMixed rectT ^ 2 :=
  wulff_polygon_minkowski rectT rect_angles rect_xsum rect_ysum (by
    rw [← wulffPolyEnergy_eq_mixed (-1, -1) _ square_xsum square_ysum, square_energy]
    norm_num)

end Coelestis.Surface.WulffPolygonMinkowskiTest
