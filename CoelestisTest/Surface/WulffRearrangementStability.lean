import Coelestis.Surface.WulffRearrangementStability

/-!
# Tests for SF-09 · approximate equality in the rearrangement inequality

Directions `0, π/2, π, 3π/2`, lengths `2` (`sqT`). Known answers:
* the L-shaped hexagon `(0,0) → (2,0) → (2,1) → (1,1) → (1,2) → (0,2) → (0,0)` has per-direction
  lengths `2` and shoelace sum `6`, so `δ = Q(x) − S(L) = 8 − 6 = 2`; its right turn
  `(2,1), (1,1), (1,2)` has `2 (q − p) × (r − q) = −2 = −δ`: the bound of
  `wulff_walk_near_convex_position` is attained;
* for the `2 × 2` square walk `δ = 0`, and `wulff_walk_hull_energy_gap` gives energy `8` against its
  own vertex hull;
* for the `4 × 1` rectangle lengths `x = (4, 1, 4, 1)` against `y = (2, 2, 2, 2)` and `λ = 1`, the
  distance bound of `wulff_poly_hull_lipschitz` is `η = 6`;
* `wulff_walk_rearrangement_near_wulff` applies to the square walk and the Wulff square.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffRearrangementStabilityTest

open Coelestis.Surface

/-- Facet directions `0, π/2, π, 3π/2` with lengths `2`. -/
noncomputable def sqT : List (ℝ × ℝ × ℝ) :=
  [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2), (π / 2 + π, 2, 2)]

/-- The `4 × 1` rectangle lengths with the square's `y` lengths. -/
noncomputable def recT : List (ℝ × ℝ × ℝ) :=
  [(0, 4, 2), (π / 2, 1, 2), (π, 4, 2), (π / 2 + π, 1, 2)]

/-- The `2 × 2` square as a walk. -/
noncomputable def sqWalk : List (ℝ × ℝ) := [(0, 2), (π / 2, 2), (π, 2), (π / 2 + π, 2)]

/-- The L-shaped hexagon as a walk. -/
noncomputable def lWalk : List (ℝ × ℝ) :=
  [(0, 2), (π / 2, 1), (π, 1), (π / 2, 1), (π, 1), (π / 2 + π, 2)]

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

theorem l_verts : wulffWalkVerts (0, 0) lWalk =
    [(0, 0), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2), (0, 0)] := by
  simp [lWalk, wulffWalkVerts, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi]
  norm_num

theorem l_area : wulffPolyShoelace (0, 0) (wulffWalkEdges lWalk) = 6 := by
  simp [lWalk, wulffWalkEdges, wulffWalkVec, wulffPolyShoelace, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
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

/-- Sharpness: for the L-shape the triple bound reads `−2 ≤ −2`, with `δ = 2` computed directly. -/
example : -(wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) -
      wulffPolyShoelace (0, 0) (wulffWalkEdges lWalk)) = -2 ∧
    2 * wulffPolyCross (((1 : ℝ), (1 : ℝ)) - (2, 1)) (((1 : ℝ), (2 : ℝ)) - (1, 1)) = -2 ∧
    -(wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) -
      wulffPolyShoelace (0, 0) (wulffWalkEdges lWalk)) ≤
      2 * wulffPolyCross (((1 : ℝ), (1 : ℝ)) - (2, 1)) (((1 : ℝ), (2 : ℝ)) - (1, 1)) := by
  have hsub : [((2 : ℝ), (1 : ℝ)), (1, 1), (1, 2)].Sublist (wulffWalkVerts (0, 0) lWalk) := by
    rw [l_verts]
    exact .cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  refine ⟨by rw [sq_area, l_area]; norm_num, by norm_num [wulffPolyCross], ?_⟩
  exact wulff_walk_near_convex_position (0, 0) (0, 0) sqT lWalk sq_angles l_nonneg l_dirs
    l_lengths l_closed _ _ _ hsub

/-- The square walk (`δ = 0`) has energy `8` against its own vertex hull. -/
example : wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk}) sqWalk = 8 := by
  obtain ⟨h1, h2⟩ := wulff_walk_hull_energy_gap (0, 0) (0, 0) sqT sqWalk sq_angles sq_nonneg
    sq_dirs sq_lengths sq_closed
  rw [sq_walk_area] at h1
  rw [sq_area, sq_walk_area] at h2
  norm_num at h2
  linarith

/-- Known answer: `η = |4 − 2| + |1 − 2| + |4 − 2| + |1 − 2| = 6` for the rectangle against the
square at `λ = 1`, and the Hausdorff bound holds with it. -/
example : (recT.map fun t => |t.2.1 - 1 * t.2.2|).sum = 6 ∧
    ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) recT},
      ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) (wulffPolyDiagX recT)},
        ‖p - (1 : ℝ) • q‖ ≤ ‖((0, 0) : ℝ × ℝ) - (1 : ℝ) • ((0, 0) : ℝ × ℝ)‖ +
          (recT.map fun t => |t.2.1 - 1 * t.2.2|).sum := by
  refine ⟨?_, (wulff_poly_hull_lipschitz 1 recT (0, 0) (0, 0)).2⟩
  norm_num [recT, abs_of_nonneg, abs_of_nonpos]

theorem sq_ysum : wulffPolyYSum sqT = 0 := by
  simp [sqT, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem sq_area_pos : 0 < wulffPolyShoelace (0, 0) (wulffPolyEdgesY sqT) := by
  simp [sqT, wulffPolyEdgesY, wulffPolyShoelace, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]

theorem sq_y_nonneg : ∀ t ∈ sqT, 0 ≤ t.2.2 := by
  intro t ht
  simp only [sqT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

/-- Non-vacuity of the rearrangement form: all hypotheses hold together for the square walk and the
Wulff square, and the constant is positive. -/
example : ∃ (C : ℝ) (T' : List (ℝ × ℝ × ℝ)), 0 < C ∧ (∀ t ∈ T', 0 ≤ t.2.1) ∧
    wulffPolyXSum T' = 0 := by
  obtain ⟨C, hC, h⟩ := wulff_walk_rearrangement_near_wulff (0, 0) sqT sq_angles sq_y_nonneg sq_ysum
    sq_area_pos _ rfl
  obtain ⟨T', -, hx, hX, -⟩ := h (0, 0) sqWalk sq_nonneg sq_closed
  exact ⟨C, T', hC, hx, hX⟩

end Coelestis.Surface.WulffRearrangementStabilityTest
