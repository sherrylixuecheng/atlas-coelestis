import Coelestis.Surface.WulffGeneralWalk

/-!
# Tests for SF-09 · walks with edges outside the facet directions

Facet directions `0, π/2, π, 3π/2`; Wulff square `[-1, 1]²` (first vertex `(-1, -1)`, sides `2`).
Known answers:
* the triangle `(0,0) → (2,2) → (0,2) → (0,0)` has an edge at angle `π/4`, not a facet direction;
  it is closed and its shoelace sum is `4` (area `2`);
* the vertices of the square are `(±1, ±1)`; the support function at `π/4` (outward normal
  `(√2/2, −√2/2)`) is `√2`, attained at `(1, −1)`; at the facet directions `π` and `3π/2` it is `1`;
* the anisotropic energy of the triangle is `2√2 · √2 + 2 + 2 = 8`;
* the Wulff inequality applies: `4 · 8 ≤ 8²`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffGeneralWalkTest

open Coelestis.Surface

/-- The Wulff square of side `2` (both length slots `2`). -/
noncomputable def sqT : List (ℝ × ℝ × ℝ) :=
  [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2), (π / 2 + π, 2, 2)]

/-- The triangle with a diagonal edge, as a walk `(angle, length)`. -/
noncomputable def tri : List (ℝ × ℝ) := [(π / 4, 2 * √2), (π, 2), (π / 2 + π, 2)]

theorem sq_angles : WulffPolyAngles (sqT.map Prod.fst) := by
  simp only [sqT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem sq_ysum : wulffPolyYSum sqT = 0 := by
  simp [sqT, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem sq_nonneg : ∀ t ∈ sqT, 0 ≤ t.2.2 := by
  intro t ht
  simp only [sqT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

theorem wulff_area : wulffPolyShoelace (-1, -1) (wulffPolyEdgesY sqT) = 8 := by
  simp [sqT, wulffPolyEdgesY, wulffPolyShoelace, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

theorem sqrt2_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem tri_closed : wulffWalkSum tri = 0 := by
  simp [tri, wulffWalkSum, wulffWalkEdges, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi,
    Prod.ext_iff]
  nlinarith [sqrt2_sq]

theorem tri_area : wulffPolyShoelace (0, 0) (wulffWalkEdges tri) = 4 := by
  simp [tri, wulffWalkEdges, wulffWalkVec, wulffPolyShoelace, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  nlinarith [sqrt2_sq]

theorem tri_nonneg : ∀ e ∈ tri, 0 ≤ e.2 := by
  intro e he
  simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> positivity

/-- The vertex list of the Wulff square. -/
theorem sq_verts : wulffPolyVerts (-1, -1) sqT = [(-1, -1), (1, -1), (1, 1), (-1, 1), (-1, -1)] := by
  simp [sqT, wulffPolyVerts, wulffPolyDir, cos_add_pi, sin_add_pi]
  norm_num

/-- Support function at the non-facet direction `π/4`: `√2`, attained at the vertex `(1, −1)`. -/
theorem supp_diag : wulffSupportFn (-1, -1) sqT (π / 4) = √2 := by
  have h := wulff_support_fn_eq (-1, -1) sqT (π / 4) (1, -1) (by rw [sq_verts]; simp) (by
    rw [sq_verts]
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    all_goals simp [wulffPolyCross, wulffPolyDir]
    nlinarith [Real.sqrt_nonneg 2])
  rw [h]
  simp [wulffPolyCross, wulffPolyDir]

/-- Support function at the facet direction `π`: the support number `1`. -/
theorem supp_pi : wulffSupportFn (-1, -1) sqT π = 1 := by
  have h := wulff_support_fn_facet (-1, -1) sqT sq_angles sq_nonneg sq_ysum
    [(0, 2, 2), (π / 2, 2, 2)] [(π / 2 + π, 2, 2)] (π, 2, 2) rfl
  rw [h]
  simp [wulffPolyYSum, wulffPolyDir, wulffPolyCross]
  norm_num

/-- Support function at the facet direction `3π/2`: the support number `1`. -/
theorem supp_down : wulffSupportFn (-1, -1) sqT (π / 2 + π) = 1 := by
  have h := wulff_support_fn_facet (-1, -1) sqT sq_angles sq_nonneg sq_ysum
    [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2)] [] (π / 2 + π, 2, 2) rfl
  rw [h]
  simp [wulffPolyYSum, wulffPolyDir, wulffPolyCross, cos_add_pi, sin_add_pi]

/-- Anisotropic energy of the triangle: `2√2 · √2 + 2 · 1 + 2 · 1 = 8`. -/
theorem tri_energy : wulffWalkCrystEnergy (-1, -1) sqT tri = 8 := by
  simp only [wulffWalkCrystEnergy, tri, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [supp_diag, supp_pi, supp_down]
  nlinarith [sqrt2_sq]

/-- The Wulff inequality applies to the triangle with its diagonal edge: `4 · 8 ≤ 8²`. -/
example : (4 : ℝ) * 8 ≤ 8 ^ 2 := by
  have h := wulff_general_walk_energy_sq (0, 0) (-1, -1) (-1, -1) sqT tri sq_angles sq_nonneg
    sq_ysum (by rw [wulff_area]; norm_num) tri_nonneg tri_closed
  rwa [tri_area, wulff_area, tri_energy] at h

/-- The facet reduction applies to the triangle: some facet-direction walk with the same energy
`8` has shoelace sum at least `4`. -/
example : ∃ L' : List (ℝ × ℝ), (4 : ℝ) ≤ wulffPolyShoelace (0, 0) (wulffWalkEdges L') ∧
    wulffWalkEnergy (-1, -1) sqT L' = 8 := by
  obtain ⟨L', -, -, -, hsh, hen⟩ :=
    wulff_walk_facet_reduction (-1, -1) sqT sq_angles sq_nonneg sq_ysum tri (0, 0) tri_nonneg
  exact ⟨L', by rwa [tri_area] at hsh, by rw [hen, tri_energy]⟩

end Coelestis.Surface.WulffGeneralWalkTest
