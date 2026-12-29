import Coelestis.Surface.WulffWalkRearrangement

/-!
# Tests for SF-09 · non-convex polygonal competitors

Directions `0, π/2, π, 3π/2`. Known answers:
* the L-shaped hexagon `(0,0) → (2,0) → (2,1) → (1,1) → (1,2) → (0,2) → (0,0)` (non-convex,
  directions `0, π/2, π, π/2, π, 3π/2`) is closed, has shoelace sum `6` (area `3`) and total length
  `2` in each of the four directions;
* its convex rearrangement is the `2 × 2` square, with shoelace sum `8`;
* with the Wulff square `[-1, 1]²` (support numbers `1`) the walk's crystalline energy is `8`;
* the rearrangement and Wulff-inequality theorems apply: `6 ≤ 8` and `6 · 8 ≤ 8²`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffWalkRearrangementTest

open Coelestis.Surface

/-- The L-shaped hexagon as a walk `(angle, length)`. -/
noncomputable def lWalk : List (ℝ × ℝ) :=
  [(0, 2), (π / 2, 1), (π, 1), (π / 2, 1), (π, 1), (π / 2 + π, 2)]

/-- Convex rearrangement (lengths `2`) and the Wulff square of side `2`. -/
noncomputable def sqT : List (ℝ × ℝ × ℝ) :=
  [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2), (π / 2 + π, 2, 2)]

theorem sq_angles : WulffPolyAngles (sqT.map Prod.fst) := by
  simp only [sqT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem l_closed : wulffWalkSum lWalk = 0 := by
  simp [lWalk, wulffWalkSum, wulffWalkEdges, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi,
    Prod.ext_iff]
  norm_num

theorem l_area : wulffPolyShoelace (0, 0) (wulffWalkEdges lWalk) = 6 := by
  simp [lWalk, wulffWalkEdges, wulffWalkVec, wulffPolyShoelace, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

theorem sq_area : wulffPolyShoelace (0, 0) (wulffPolyEdgesX sqT) = 8 := by
  simp [sqT, wulffPolyEdgesX, wulffPolyShoelace, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

theorem wulff_area : wulffPolyShoelace (-1, -1) (wulffPolyEdgesY sqT) = 8 := by
  simp [sqT, wulffPolyEdgesY, wulffPolyShoelace, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

theorem sq_ysum : wulffPolyYSum sqT = 0 := by
  simp [sqT, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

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

/-- Crystalline energy of the L-shape with unit support numbers: total length `8`. -/
theorem l_energy : wulffWalkEnergy (-1, -1) sqT lWalk = 8 := by
  have hm : sqT.map (fun t => wulffWalkLength lWalk t.1) = sqT.map (fun t => t.2.1) :=
    List.map_congr_left l_lengths
  unfold wulffWalkEnergy
  rw [hm]
  simp [sqT, wulffPolySupport, wulffPolyDir, wulffPolyCross, cos_add_pi, sin_add_pi]
  norm_num

/-- The rearrangement theorem applies: the square closes and `6 ≤ 8`. -/
example : wulffPolyXSum sqT = 0 ∧ (6 : ℝ) ≤ 8 := by
  obtain ⟨hX, h⟩ := wulff_walk_area_le (0, 0) (0, 0) sqT lWalk sq_angles l_nonneg l_dirs
    l_lengths l_closed
  rw [l_area, sq_area] at h
  exact ⟨hX, h⟩

/-- The Wulff inequality applies to the non-convex walk: `6 · 8 ≤ 8²`. -/
example : (6 : ℝ) * 8 ≤ 8 ^ 2 := by
  have h := wulff_walk_energy_sq (0, 0) (-1, -1) (-1, -1) sqT lWalk sq_angles l_nonneg l_dirs
    l_lengths l_closed sq_ysum (by rw [wulff_area]; norm_num)
  rwa [l_area, wulff_area, l_energy] at h

end Coelestis.Surface.WulffWalkRearrangementTest
