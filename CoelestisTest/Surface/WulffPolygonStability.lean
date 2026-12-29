import Coelestis.Surface.WulffPolygonStability

/-!
# Tests for SF-09 · quantitative stability of the polygonal Wulff inequality

Facet directions `0, π/2, π, 3π/2`; Wulff square `y = (2, 2, 2, 2)` (`sqT`), competitor the
`4 × 1` rectangle `x = (4, 1, 4, 1)` (`recT`). Known answers: `Q(y) = 8`, `Q(x) = 8`,
`B(x, y) = 10`, so `Q(y)(B² − Q(x)Q(y)) = 288` and `∑ (Q(y)xᵢ − B yᵢ)² = 4 · 144 = 576`; the
stability theorem therefore forces its constant to satisfy `c ≤ 1/2`. The walk form applies to the
`2 × 2` square walk with `W` the vertex hull of the Wulff square (all hypotheses hold together).
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffPolygonStabilityTest

open Coelestis.Surface

/-- Wulff square: directions `0, π/2, π, 3π/2`, edge lengths `2`. -/
noncomputable def sqT : List (ℝ × ℝ × ℝ) :=
  [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2), (π / 2 + π, 2, 2)]

/-- The `4 × 1` rectangle on the same directions, with the square's `y` lengths. -/
noncomputable def recT : List (ℝ × ℝ × ℝ) :=
  [(0, 4, 2), (π / 2, 1, 2), (π, 4, 2), (π / 2 + π, 1, 2)]

/-- The `2 × 2` square as a walk. -/
noncomputable def sqWalk : List (ℝ × ℝ) := [(0, 2), (π / 2, 2), (π, 2), (π / 2 + π, 2)]

theorem sq_angles : WulffPolyAngles (sqT.map Prod.fst) := by
  simp only [sqT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [Real.pi_pos]

theorem sq_ysum : wulffPolyYSum sqT = 0 := by
  simp [sqT, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem rec_xsum : wulffPolyXSum recT = 0 := by
  simp [recT, wulffPolyXSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem sq_Q : wulffPolyMixed (wulffPolyDiagY sqT) = 8 := by
  simp [sqT, wulffPolyDiagY, wulffPolyMixed, wulffPolyYSum, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

theorem rec_Q : wulffPolyMixed (wulffPolyDiagX recT) = 8 := by
  simp [recT, wulffPolyDiagX, wulffPolyMixed, wulffPolyYSum, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

theorem rec_B : wulffPolyMixed recT = 10 := by
  simp [recT, wulffPolyMixed, wulffPolyYSum, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

theorem rec_map : recT.map (fun t => (t.1, t.2.2)) = sqT.map (fun t => (t.1, t.2.2)) := by
  simp [recT, sqT]

/-- Known answer: the stability constant of the square is at most `1/2`. -/
example : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 := by
  obtain ⟨c, hc, hstab⟩ := wulff_polygon_minkowski_stability sqT sq_angles sq_ysum
    (by rw [sq_Q]; norm_num)
  have h := hstab recT rec_map rec_xsum
  rw [sq_Q, rec_Q, rec_B] at h
  norm_num [recT] at h
  exact ⟨c, hc, by linarith⟩

theorem sq_area : 0 < wulffPolyShoelace (0, 0) (wulffPolyEdgesY sqT) := by
  simp [sqT, wulffPolyEdgesY, wulffPolyShoelace, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]

theorem sq_y_nonneg : ∀ t ∈ sqT, 0 ≤ t.2.2 := by
  intro t ht
  simp only [sqT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

theorem sqWalk_nonneg : ∀ e ∈ sqWalk, 0 ≤ e.2 := by
  intro e he
  simp only [sqWalk, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> norm_num

theorem sqWalk_closed : wulffWalkSum sqWalk = 0 := by
  simp [sqWalk, wulffWalkSum, wulffWalkEdges, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi,
    Prod.ext_iff]

/-- Non-vacuity of the walk form: all hypotheses hold together for the square walk and the Wulff
square, and the reduced lengths are nonnegative with area gap controlled by the deficit. -/
example : ∃ (c : ℝ) (T' : List (ℝ × ℝ × ℝ)), 0 < c ∧ (∀ t ∈ T', 0 ≤ t.2.1) ∧
    wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk) ≤
      wulffPolyShoelace (0, 0) (wulffPolyEdgesX T') := by
  obtain ⟨c, hc, h⟩ := wulff_walk_deficit_stability (0, 0) sqT sq_angles sq_y_nonneg sq_ysum
    sq_area _ rfl
  obtain ⟨T', -, hx, -, -, harea, -⟩ := h (0, 0) sqWalk sqWalk_nonneg sqWalk_closed
  exact ⟨c, T', hc, hx, harea⟩

end Coelestis.Surface.WulffPolygonStabilityTest
