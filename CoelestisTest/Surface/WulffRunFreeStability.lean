import Coelestis.Surface.WulffRunFreeStability

/-!
# Tests for SF-09 · run-free estimates for nearly optimal facet walks

Directions `0, π/2, π, 3π/2` (`sqT`, lengths `2`), the `2 × 2` square walk `sqWalk` (`S = Q = 8`).
Checks:
* known answer: the moment of the edges in direction `π/2` is `2 · ((2,0) × (0,1)) = 4`;
* non-vacuity: the hypotheses of all three run-free estimates hold together for the square walk;
  the per-direction bound at the vertex `(2, 0)` is attained, `2 (2 · 2 − 4) = 0 = Q − S`;
* known answer for the run-merge lemma: splitting the first edge of the square walk into two edges of
  length `1` keeps the shoelace sum `8`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffRunFreeStabilityTest

open Coelestis.Surface

/-- Facet directions `0, π/2, π, 3π/2` with lengths `2`. -/
noncomputable def sqT : List (ℝ × ℝ × ℝ) :=
  [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2), (π / 2 + π, 2, 2)]

/-- The `2 × 2` square as a walk. -/
noncomputable def sqWalk : List (ℝ × ℝ) := [(0, 2), (π / 2, 2), (π, 2), (π / 2 + π, 2)]

theorem sq_angles : WulffPolyAngles (sqT.map Prod.fst) := by
  simp only [sqT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [Real.pi_pos]

theorem sq_area : wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) = 8 := by
  simp [sqT, wulffPolyEdgesX, wulffPolyShoelace, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

theorem sq_walk_area : wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk) = 8 := by
  simp [sqWalk, wulffWalkEdges, wulffWalkVec, wulffPolyShoelace, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

theorem sq_closed : wulffWalkSum sqWalk = 0 := by
  simp [sqWalk, wulffWalkSum, wulffWalkEdges, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi,
    Prod.ext_iff]

theorem sq_lengths : ∀ t ∈ sqT, wulffWalkLength sqWalk t.1 = t.2.1 := by
  intro t ht
  simp only [sqT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    norm_num [sqWalk, wulffWalkLength, wulffPolyDir, cos_add_pi, sin_add_pi]

theorem sq_nonneg : ∀ e ∈ sqWalk, 0 ≤ e.2 := by
  intro e he
  simp only [sqWalk, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> norm_num

theorem sq_dirs : ∀ e ∈ sqWalk, ∃ t ∈ sqT, wulffPolyDir e.1 = wulffPolyDir t.1 := by
  intro e he
  simp only [sqWalk, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨(0, 2, 2), by simp [sqT], rfl⟩
  · exact ⟨(π / 2, 2, 2), by simp [sqT], rfl⟩
  · exact ⟨(π, 2, 2), by simp [sqT], rfl⟩
  · exact ⟨(π / 2 + π, 2, 2), by simp [sqT], rfl⟩

theorem sq_verts :
    wulffWalkVerts (0, 0) sqWalk = [(0, 0), (2, 0), (2, 2), (0, 2), (0, 0)] := by
  simp [sqWalk, wulffWalkVerts, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi]

/-- Known answer: the moment of the edges in direction `π/2` (one edge, length `2`, starting at
`(2, 0)`) is `4`. -/
theorem sq_moment :
    ((sqWalk.zip (wulffWalkVerts (0, 0) sqWalk)).map fun q =>
        if wulffPolyDir q.1.1 = wulffPolyDir (π / 2) then
          q.1.2 * wulffPolyCross q.2 (wulffPolyDir (π / 2)) else 0).sum = 4 := by
  rw [sq_verts]
  simp [sqWalk, wulffPolyDir, wulffPolyCross, cos_add_pi, sin_add_pi, Prod.ext_iff]
  norm_num

/-- Non-vacuity of the per-direction bound, applied at the vertex `(0, 2)` (left side `−8`). -/
example : 2 * (wulffWalkLength sqWalk (π / 2) * wulffPolyCross (0, 2) (wulffPolyDir (π / 2)) -
      ((sqWalk.zip (wulffWalkVerts (0, 0) sqWalk)).map fun q =>
        if wulffPolyDir q.1.1 = wulffPolyDir (π / 2) then
          q.1.2 * wulffPolyCross q.2 (wulffPolyDir (π / 2)) else 0).sum) ≤
    wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) -
      wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk) :=
  wulff_walk_direction_moment_gap (0, 0) (0, 0) sqT sqWalk sq_angles sq_nonneg sq_dirs sq_lengths
    sq_closed (π / 2) (0, 2) (by rw [sq_verts]; simp)

/-- Known answer: at the vertex `(2, 0)` the left side is `2 (2 · 2 − 4) = 0`, which attains the
bound `Q − S = 0`. -/
example : 2 * (wulffWalkLength sqWalk (π / 2) * wulffPolyCross (2, 0) (wulffPolyDir (π / 2)) -
      ((sqWalk.zip (wulffWalkVerts (0, 0) sqWalk)).map fun q =>
        if wulffPolyDir q.1.1 = wulffPolyDir (π / 2) then
          q.1.2 * wulffPolyCross q.2 (wulffPolyDir (π / 2)) else 0).sum) = 0 ∧
    wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) -
      wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk) = 0 := by
  have hX : wulffWalkLength sqWalk (π / 2) = 2 := sq_lengths (π / 2, 2, 2) (by simp [sqT])
  rw [sq_moment, hX, sq_area, sq_walk_area]
  simp [wulffPolyDir, wulffPolyCross]
  norm_num

/-- Non-vacuity of the run-free energy gap for the square walk. -/
example : wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk}) sqWalk ≤
    wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk) + sqT.length *
      (wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) -
        wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk)) / 2 :=
  (wulff_walk_hull_energy_gap_facets (0, 0) (0, 0) sqT sqWalk sq_angles sq_nonneg sq_dirs
    sq_lengths sq_closed).2

/-- Non-vacuity of the vertex slack for the square walk (`η = 1`, vertex `(0,0)`). -/
example : (∀ w ∈ wulffWalkVerts (0, 0) sqWalk, ‖w - (0, 0)‖ ≤ 1) ∨
    ∃ b : ℝ × ℝ, 1 < ‖b‖ ∧ ∀ w ∈ wulffWalkVerts (0, 0) sqWalk,
      wulffPolyCross (w - (0, 0)) b ≤
        (wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) -
          wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk)) / 2 + 2 * 1 * ‖b‖ :=
  wulff_walk_runfree_vertex_slack (0, 0) (0, 0) sqT sqWalk sq_angles sq_nonneg sq_dirs sq_lengths
    sq_closed 1 one_pos (0, 0) (by rw [sq_verts]; simp)

/-- Known answer for the run-merge lemma: the square walk with its first edge split into two unit
edges has shoelace sum `8`. -/
example : wulffPolyShoelace (0, 0)
    (wulffWalkEdges ([] ++ (0, 1) :: (0, 1) :: [(π / 2, 2), (π, 2), (π / 2 + π, 2)])) = 8 := by
  have h := (wulff_walk_merge_run (0, 0) [] [(π / 2, 2), (π, 2), (π / 2 + π, 2)] 0 0 1 1 rfl
    zero_le_one zero_le_one).1
  rw [← h, show ((1 : ℝ) + 1) = 2 by norm_num, List.nil_append]
  exact sq_walk_area

end Coelestis.Surface.WulffRunFreeStabilityTest
