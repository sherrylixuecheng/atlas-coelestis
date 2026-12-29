import Coelestis.Surface.WulffCircumscribedPolygon
import CoelestisTest.Surface.WulffRunFreeStability

/-!
# Tests for SF-09 · the circumscribed facet polygon of a facet walk

Directions `0, π/2, π, 3π/2` (`sqT`, lengths `2`) and the `2 × 2` square walk `sqWalk`
(`S = Q = 8`), reused from the round-20 tests. Checks:
* known answer: the circumscribed facet polygon of the square walk has `B(x, z) = E_K(L) = 8`
  (`wulff_walk_circumscribed_facet_polygon` together with `wulff_walk_hull_energy_gap_facets` at `δ = 0`);
* non-vacuity: the hypotheses of `wulff_walk_circumscribed_stability` and `wulff_walk_circumscribed_near_rearrangement` hold for the square walk, and their
  conclusions are obtained there.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffCircumscribedPolygonTest

open Coelestis.Surface Coelestis.Surface.WulffRunFreeStabilityTest

theorem sq_ne : wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk) ≠ 0 := by
  rw [sq_walk_area]; norm_num

/-- Known answer: the circumscribed facet polygon of the square walk has `B(x, z) = 8`. -/
example : ∃ Z : List (ℝ × ℝ × ℝ),
    Z.map (fun t => (t.1, t.2.1)) = sqT.map (fun t => (t.1, t.2.1)) ∧ wulffPolyMixed Z = 8 := by
  obtain ⟨-, Z, hZx, -, -, -, -, -, -, -, -, hE⟩ :=
    wulff_walk_circumscribed_facet_polygon (0, 0) sqT sqWalk sq_angles sq_nonneg sq_dirs
      sq_lengths sq_closed sq_ne
  have h52 := wulff_walk_hull_energy_gap_facets (0, 0) (0, 0) sqT sqWalk sq_angles sq_nonneg
    sq_dirs sq_lengths sq_closed
  rw [sq_area, sq_walk_area] at h52
  obtain ⟨h1, h2⟩ := h52
  norm_num at h2
  refine ⟨Z, hZx, ?_⟩
  rw [hE]
  linarith

/-- Non-vacuity of `wulff_walk_circumscribed_stability` on the square walk. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)), wulffPolyYSum Z = 0 ∧
    c * (Z.map fun t => (wulffPolyMixed (wulffPolyDiagX sqT) * t.2.2 -
        wulffPolyMixed Z * t.2.1) ^ 2).sum ≤
      wulffPolyMixed (wulffPolyDiagX sqT) *
        ((8 + sqT.length * (wulffPolyMixed (wulffPolyDiagX sqT) - 8) / 2) ^ 2 -
          wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX sqT)) := by
  obtain ⟨c, hc, h⟩ := wulff_walk_circumscribed_stability sqT sq_angles
  obtain ⟨w, Z, -, -, hY, -, -, -, hineq⟩ :=
    h (0, 0) sqWalk sq_nonneg sq_dirs sq_lengths sq_closed (by rw [sq_walk_area]; norm_num)
  rw [sq_walk_area] at hineq
  exact ⟨c, hc, w, Z, hY, hineq⟩

/-- Non-vacuity of `wulff_walk_circumscribed_near_rearrangement` on the square walk (rearrangement started at the origin). -/
example : ∃ C : ℝ, 0 < C ∧ ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)), wulffPolyYSum Z = 0 ∧
    ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) (wulffPolyDiagX sqT)},
      ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z},
        ‖p - ((w - (wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX sqT)) • ((0, 0) : ℝ × ℝ)) +
          (wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX sqT)) • q)‖ ≤
          (Z.map fun t => |t.2.2 - wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX sqT) * t.2.1|).sum := by
  obtain ⟨C, hC, h⟩ := wulff_walk_circumscribed_near_rearrangement sqT sq_angles
  obtain ⟨w, Z, -, -, hY, -, -, -, hH⟩ :=
    h (0, 0) (0, 0) sqWalk sq_nonneg sq_dirs sq_lengths sq_closed (by rw [sq_walk_area]; norm_num)
  exact ⟨C, hC, w, Z, hY, (hH _ _ rfl rfl).2.2⟩

end Coelestis.Surface.WulffCircumscribedPolygonTest
