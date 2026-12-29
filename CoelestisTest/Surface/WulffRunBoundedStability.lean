import Coelestis.Surface.WulffRunBoundedStability

/-!
# Tests for SF-09 · run-bounded stability of the rearrangement equality

Directions `0, π/2, π, 3π/2` (`sqT`, lengths `2`). Checks:
* non-vacuity: the `2 × 2` square walk (`4` edges, total length `8`, `S = Q = 8`) satisfies all
  hypotheses of `wulff_walk_runbounded_hull_stable` and `wulff_walk_runbounded_vertex_near_boundary`
  with `R = 4`, `M = 8`, `σ = 8`, `ε = 1`;
* known answers for the degenerate walk `+1, −1, +1, −1` along the first axis (why `σ > 0` is
  needed): its shoelace sum and that of its convex rearrangement (lengths `2, 0, 2, 0`) are both `0`,
  its vertices are `(0,0), (1,0), (0,0), (1,0), (0,0)` (hull: a unit segment) and the rearrangement's
  vertices are `(0,0), (2,0), (2,0), (0,0), (0,0)` (a segment of length `2`).
-/

set_option autoImplicit false

open Real
open scoped Pointwise

namespace Coelestis.Surface.WulffRunBoundedStabilityTest

open Coelestis.Surface

/-- Facet directions `0, π/2, π, 3π/2` with lengths `2`. -/
noncomputable def sqT : List (ℝ × ℝ × ℝ) :=
  [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2), (π / 2 + π, 2, 2)]

/-- The `2 × 2` square as a walk. -/
noncomputable def sqWalk : List (ℝ × ℝ) := [(0, 2), (π / 2, 2), (π, 2), (π / 2 + π, 2)]

/-- Degenerate back-and-forth walk. -/
noncomputable def segWalk : List (ℝ × ℝ) := [(0, 1), (π, 1), (0, 1), (π, 1)]

/-- Its per-direction lengths on the square's directions. -/
noncomputable def segT : List (ℝ × ℝ × ℝ) :=
  [(0, 2, 2), (π / 2, 0, 2), (π, 2, 2), (π / 2 + π, 0, 2)]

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

theorem sq_total : (sqWalk.map Prod.snd).sum ≤ 8 := by
  norm_num [sqWalk]

/-- Non-vacuity of the hull form: all hypotheses hold together for the square walk. -/
example : ∃ c : ℝ × ℝ,
    (∀ p ∈ convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk},
      ∃ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) (wulffPolyDiagX sqT)}, ‖p - q‖ ≤ 1) ∧
    (∀ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) (wulffPolyDiagX sqT)},
      ∃ p ∈ convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk}, ‖p - q‖ ≤ 1) := by
  obtain ⟨δ, hδ, h⟩ := wulff_walk_runbounded_hull_stable (sqT.map Prod.fst) sq_angles 4 8 8 1
    (by norm_num) one_pos
  exact h (0, 0) (0, 0) sqT sqWalk rfl sq_nonneg sq_dirs sq_lengths sq_closed (by simp [sqWalk])
    sq_total (by rw [sq_walk_area]) (by rw [sq_area, sq_walk_area]; linarith)

/-- Non-vacuity of the vertex form for the square walk. -/
example : ∃ c : ℝ × ℝ, ∀ u ∈ wulffWalkVerts (0, 0) sqWalk,
    (∃ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) (wulffPolyDiagX sqT)}, ‖u - q‖ ≤ 1) ∧
    ∃ ψ : ℝ, ∀ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) (wulffPolyDiagX sqT)},
      wulffPolyCross q (wulffPolyDir ψ) ≤ wulffPolyCross u (wulffPolyDir ψ) + 1 := by
  obtain ⟨δ, hδ, h⟩ := wulff_walk_runbounded_vertex_near_boundary (sqT.map Prod.fst) sq_angles 4 8
    8 1 (by norm_num) one_pos
  exact h (0, 0) (0, 0) sqT sqWalk rfl sq_nonneg sq_dirs sq_lengths sq_closed (by simp [sqWalk])
    sq_total (by rw [sq_walk_area]) (by rw [sq_area, sq_walk_area]; linarith)

/-- Known answers for the degenerate walk: `S = Q = 0`. -/
example : wulffPolyShoelace (0, 0) (wulffWalkEdges segWalk) = 0 ∧
    wulffPolyShoelace (0, 0) (wulffPolyEdgesX segT) = 0 := by
  constructor
  · simp [segWalk, wulffWalkEdges, wulffWalkVec, wulffPolyShoelace, wulffPolyDir, wulffPolyCross]
  · simp [segT, wulffPolyEdgesX, wulffPolyShoelace, wulffPolyDir, wulffPolyCross, cos_add_pi,
      sin_add_pi]

/-- Known answers: the walk's vertices span a unit segment, its rearrangement a segment of
length `2`. -/
example : wulffWalkVerts (0, 0) segWalk = [(0, 0), (1, 0), (0, 0), (1, 0), (0, 0)] ∧
    wulffPolyVerts (0, 0) (wulffPolyDiagX segT) = [(0, 0), (2, 0), (2, 0), (0, 0), (0, 0)] := by
  constructor
  · simp [segWalk, wulffWalkVerts, wulffWalkVec, wulffPolyDir]
  · simp [segT, wulffPolyDiagX, wulffPolyVerts, wulffPolyDir, cos_add_pi, sin_add_pi]

end Coelestis.Surface.WulffRunBoundedStabilityTest
