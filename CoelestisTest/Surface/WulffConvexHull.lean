import Coelestis.Surface.WulffConvexHull

/-!
# Tests for SF-09 · Wulff polygon as half-plane intersection, set-supremum support function

Facet directions `0, π/2, π, 3π/2`; Wulff square `[-1, 1]²` (first vertex `(-1, -1)`, sides `2`).
Known answers:
* `(2, 0)` violates the facet inequality of edge `π/2` (`⟨p, (1, 0)⟩ ≤ 1`), so it is neither in the
  half-plane intersection nor in the convex hull of the vertices;
* `(0, 0)`, the midpoint of the vertices `(-1, -1)` and `(1, 1)`, is in the hull, hence in `W`;
* the set-supremum support function at `π/4` is `√2` (attained at `(1, −1)`);
* the triangle `(0,0) → (2,2) → (0,2)` has energy `8` in the set-supremum form, and `4 · 8 ≤ 8²`;
* for the four unit tensions, `(0, 0)` lies in the Wulff set, hence in the hull of the constructed
  polygon's vertices.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffConvexHullTest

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

theorem sq_verts : wulffPolyVerts (-1, -1) sqT = [(-1, -1), (1, -1), (1, 1), (-1, 1), (-1, -1)] := by
  simp [sqT, wulffPolyVerts, wulffPolyDir, cos_add_pi, sin_add_pi]
  norm_num

/-- `(2, 0)` violates the inequality of the facet `π/2`, whose start vertex is `(1, -1)`. -/
theorem two_zero_not_mem : ((2 : ℝ), (0 : ℝ)) ∉ wulffPolyHalfPlanes (-1, -1) sqT := by
  intro h
  have := h [(0, 2, 2)] [(π, 2, 2), (π / 2 + π, 2, 2)] (π / 2, 2, 2) rfl
  simp [wulffPolyYSum, wulffPolyDir, wulffPolyCross] at this
  norm_num at this

/-- Hence `(2, 0)` is not in the convex hull of the vertices. -/
example : ((2 : ℝ), (0 : ℝ)) ∉ convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) sqT} := by
  rw [← wulff_halfplanes_eq_convexHull (-1, -1) sqT sq_angles sq_nonneg sq_ysum]
  exact two_zero_not_mem

/-- `(0, 0)` is the midpoint of two vertices, so it lies in the hull and therefore in `W`. -/
example : ((0 : ℝ), (0 : ℝ)) ∈ wulffPolyHalfPlanes (-1, -1) sqT := by
  rw [wulff_halfplanes_eq_convexHull (-1, -1) sqT sq_angles sq_nonneg sq_ysum]
  have h1 : ((-1 : ℝ), (-1 : ℝ)) ∈ {u | u ∈ wulffPolyVerts (-1, -1) sqT} := by
    show _ ∈ wulffPolyVerts _ _
    rw [sq_verts]; simp
  have h2 : ((1 : ℝ), (1 : ℝ)) ∈ {u | u ∈ wulffPolyVerts (-1, -1) sqT} := by
    show _ ∈ wulffPolyVerts _ _
    rw [sq_verts]; simp
  have h := convex_convexHull ℝ _ (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ h2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have he : (1 / 2 : ℝ) • ((-1 : ℝ), (-1 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ)) = (0, 0) := by
    ext <;> norm_num
  rwa [he] at h

/-- Vertex-list support function at `π/4`: `√2`, attained at `(1, −1)`. -/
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

/-- The set supremum of `⟨p, n(π/4)⟩` over `W` is `√2`. -/
theorem set_supp_diag : wulffSetSupport (wulffPolyHalfPlanes (-1, -1) sqT) (π / 4) = √2 := by
  rw [← wulff_support_fn_eq_sSup (-1, -1) sqT sq_angles sq_nonneg sq_ysum, supp_diag]

theorem supp_pi : wulffSupportFn (-1, -1) sqT π = 1 := by
  have h := wulff_support_fn_facet (-1, -1) sqT sq_angles sq_nonneg sq_ysum
    [(0, 2, 2), (π / 2, 2, 2)] [(π / 2 + π, 2, 2)] (π, 2, 2) rfl
  rw [h]
  simp [wulffPolyYSum, wulffPolyDir, wulffPolyCross]
  norm_num

theorem supp_down : wulffSupportFn (-1, -1) sqT (π / 2 + π) = 1 := by
  have h := wulff_support_fn_facet (-1, -1) sqT sq_angles sq_nonneg sq_ysum
    [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2)] [] (π / 2 + π, 2, 2) rfl
  rw [h]
  simp [wulffPolyYSum, wulffPolyDir, wulffPolyCross, cos_add_pi, sin_add_pi]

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

/-- Set-supremum energy of the triangle: `2√2 · √2 + 2 · 1 + 2 · 1 = 8`. -/
theorem tri_set_energy : wulffWalkSetEnergy (wulffPolyHalfPlanes (-1, -1) sqT) tri = 8 := by
  rw [wulff_walk_set_energy_eq (-1, -1) sqT sq_angles sq_nonneg sq_ysum]
  simp only [wulffWalkCrystEnergy, tri, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [supp_diag, supp_pi, supp_down]
  nlinarith [sqrt2_sq]

/-- The standard-form Wulff inequality applies to the triangle: `4 · 8 ≤ 8²`. -/
example : (4 : ℝ) * 8 ≤ 8 ^ 2 := by
  have h := wulff_halfplane_walk_energy_sq (0, 0) (-1, -1) (-1, -1) sqT tri sq_angles sq_nonneg
    sq_ysum (by rw [wulff_area]; norm_num) tri_nonneg tri_closed
  rwa [tri_area, wulff_area, tri_set_energy] at h

/-- Four unit tensions on the square's normals. -/
noncomputable def unitG : List (ℝ × ℝ) := [(0, 1), (π / 2, 1), (π, 1), (π / 2 + π, 1)]

theorem unit_angles : WulffPolyAngles (unitG.map Prod.fst) := by
  simp only [unitG, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem unit_pos : ∀ g ∈ unitG, 0 < g.2 := by
  intro g hg
  simp only [unitG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> norm_num

theorem origin_mem_unit : ((0 : ℝ), (0 : ℝ)) ∈ wulffTensionSet unitG := by
  intro g hg
  simp only [unitG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [wulffPolyCross]

/-- `(0, 0)` lies in the convex hull of the vertices of the constructed Wulff polygon. -/
example : ∃ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
    ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w K} := by
  obtain ⟨w, K, -, -, -, -, hset, -⟩ := wulff_tension_convexHull unitG unit_angles unit_pos
  exact ⟨w, K, hset ▸ origin_mem_unit⟩

end Coelestis.Surface.WulffConvexHullTest
