import Coelestis.Surface.WulffWalkConvexPosition

/-!
# Tests for SF-09 · equality in the rearrangement inequality

Directions `0, π/2, π, 3π/2`, all lengths `2` (`sqT`). Known answers:
* the `2 × 2` square walk `sqWalk` from `(0, 0)` has vertex list
  `(0,0), (2,0), (2,2), (0,2), (0,0)` and shoelace sum `8`, equal to that of its convex
  rearrangement, so every hypothesis of the equality theorems holds together;
* its anisotropic energy against its own vertex hull is `8` (`wulff_walk_eq_hull_energy`), and
  `wulff_walk_eq_hull_polygon` applies;
* the L-shaped hexagon `(0,0) → (2,0) → (2,1) → (1,1) → (1,2) → (0,2) → (0,0)` has the same
  per-direction lengths but the right turn `(2,1), (1,1), (1,2)`; by
  `wulff_walk_eq_convex_position` its shoelace sum is not `8` (it is `6`, round 4).
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffWalkConvexPositionTest

open Coelestis.Surface

/-- Facet directions `0, π/2, π, 3π/2` with lengths `2`. -/
noncomputable def sqT : List (ℝ × ℝ × ℝ) :=
  [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2), (π / 2 + π, 2, 2)]

/-- The `2 × 2` square as a walk. -/
noncomputable def sqWalk : List (ℝ × ℝ) := [(0, 2), (π / 2, 2), (π, 2), (π / 2 + π, 2)]

/-- The L-shaped hexagon as a walk. -/
noncomputable def lWalk : List (ℝ × ℝ) :=
  [(0, 2), (π / 2, 1), (π, 1), (π / 2, 1), (π, 1), (π / 2 + π, 2)]

theorem sq_angles : WulffPolyAngles (sqT.map Prod.fst) := by
  simp only [sqT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem sq_verts : wulffWalkVerts (0, 0) sqWalk = [(0, 0), (2, 0), (2, 2), (0, 2), (0, 0)] := by
  simp [sqWalk, wulffWalkVerts, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi]

theorem sq_closed : wulffWalkSum sqWalk = 0 := by
  simp [sqWalk, wulffWalkSum, wulffWalkEdges, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi,
    Prod.ext_iff]

theorem sq_walk_area : wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk) = 8 := by
  simp [sqWalk, wulffWalkEdges, wulffWalkVec, wulffPolyShoelace, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

theorem sq_area : wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) = 8 := by
  simp [sqT, wulffPolyEdgesX, wulffPolyShoelace, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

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

theorem sq_eq : wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk) =
    wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) := by
  rw [sq_walk_area, sq_area]

/-- The square walk measured with its own vertex hull: energy `8`, its shoelace sum. -/
example : wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk}) sqWalk = 8 := by
  rw [wulff_walk_eq_hull_energy (0, 0) (0, 0) sqT sqWalk sq_angles sq_nonneg sq_dirs sq_lengths
    sq_closed sq_eq, sq_walk_area]

/-- The hull theorem applies to the square walk. -/
example : ∃ (w : ℝ × ℝ) (T' : List (ℝ × ℝ × ℝ)),
    (∀ t ∈ T', wulffWalkLength sqWalk t.1 = t.2.2) ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk} =
        convexHull ℝ {u | u ∈ wulffPolyVerts w T'} := by
  obtain ⟨w, T', -, -, -, -, -, hlen, hK⟩ := wulff_walk_eq_hull_polygon (0, 0) (0, 0) sqT sqWalk
    sq_angles sq_nonneg sq_dirs sq_lengths sq_closed sq_eq (by rw [sq_walk_area]; norm_num)
  exact ⟨w, T', hlen, hK⟩

theorem l_verts : wulffWalkVerts (0, 0) lWalk =
    [(0, 0), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2), (0, 0)] := by
  simp [lWalk, wulffWalkVerts, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi]
  norm_num

theorem l_closed : wulffWalkSum lWalk = 0 := by
  simp [lWalk, wulffWalkSum, wulffWalkEdges, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi,
    Prod.ext_iff]
  norm_num

theorem l_lengths : ∀ t ∈ sqT, wulffWalkLength lWalk t.1 = t.2.1 := by
  intro t ht
  simp only [sqT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    norm_num [lWalk, wulffWalkLength, wulffPolyDir, cos_add_pi, sin_add_pi]

theorem l_nonneg : ∀ e ∈ lWalk, 0 ≤ e.2 := by
  intro e he
  simp only [lWalk, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem l_dirs : ∀ e ∈ lWalk, ∃ t ∈ sqT, wulffPolyDir e.1 = wulffPolyDir t.1 := by
  intro e he
  simp only [lWalk, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 2, 2), by simp [sqT], rfl⟩
  · exact ⟨(π / 2, 2, 2), by simp [sqT], rfl⟩
  · exact ⟨(π, 2, 2), by simp [sqT], rfl⟩
  · exact ⟨(π / 2, 2, 2), by simp [sqT], rfl⟩
  · exact ⟨(π, 2, 2), by simp [sqT], rfl⟩
  · exact ⟨(π / 2 + π, 2, 2), by simp [sqT], rfl⟩

/-- The non-convex L-shape does not attain equality: its vertices `(2,1), (1,1), (1,2)` turn right. -/
example : wulffPolyShoelace (0, 0) (wulffWalkEdges lWalk) ≠
    wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) := by
  intro h
  have hsub : [((2 : ℝ), (1 : ℝ)), (1, 1), (1, 2)].Sublist (wulffWalkVerts (0, 0) lWalk) := by
    rw [l_verts]
    exact .cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  have := wulff_walk_eq_convex_position (0, 0) (0, 0) sqT lWalk sq_angles l_nonneg l_dirs
    l_lengths l_closed h _ _ _ hsub
  norm_num [wulffPolyCross] at this

end Coelestis.Surface.WulffWalkConvexPositionTest
