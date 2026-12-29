import Coelestis.Surface.WulffHullTranslate
import CoelestisTest.Surface.WulffWalkConvexPosition

/-!
# Tests for SF-09 · polygons with equal per-direction lengths and the literal hull form

Known answers:
* the unit square `uT` (angles `0, π/2, π, 3π/2`, lengths `1`) from `(0, 0)` has vertex list
  `(0,0), (1,0), (1,1), (0,1), (0,0)`;
* the list `vT` (angles `π/2, 3π/4, π, 3π/2, 2π`, lengths `1, 0, 1, 1, 1`: another cyclic start, a
  zero-length entry and the representative `2π` of direction `0`) from `(1, 0)` has vertex list
  `(1,0), (1,1), (1,1), (0,1), (0,0), (1,0)`, the same set; both are admissible, `uT` is closed and
  the per-direction lengths agree, so `wulff_poly_hull_translate` applies;
* `wulff_walk_eq_hull_polygon` in literal form applies to the `2 × 2` square walk of the round-11 tests.
-/

set_option autoImplicit false

open Real
open scoped Pointwise

namespace Coelestis.Surface.WulffHullTranslateTest

open Coelestis.Surface
open Coelestis.Surface.WulffWalkConvexPositionTest

/-- The unit square. -/
noncomputable def uT : List (ℝ × ℝ × ℝ) :=
  [(0, 1, 1), (π / 2, 1, 1), (π, 1, 1), (π / 2 + π, 1, 1)]

/-- The unit square started at another edge, with a zero-length entry and the angle `2π`. -/
noncomputable def vT : List (ℝ × ℝ × ℝ) :=
  [(π / 2, 1, 1), (3 * π / 4, 0, 0), (π, 1, 1), (π / 2 + π, 1, 1), (2 * π, 1, 1)]

theorem uT_angles : WulffPolyAngles (uT.map Prod.fst) := by
  simp only [uT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem vT_angles : WulffPolyAngles (vT.map Prod.fst) := by
  simp only [vT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem uT_closed : wulffPolyYSum uT = 0 := by
  simp [uT, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem uT_verts : wulffPolyVerts (0, 0) uT = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)] := by
  simp [uT, wulffPolyVerts, wulffPolyDir, cos_add_pi, sin_add_pi]

theorem vT_verts : wulffPolyVerts (1, 0) vT = [(1, 0), (1, 1), (1, 1), (0, 1), (0, 0), (1, 0)] := by
  simp [vT, wulffPolyVerts, wulffPolyDir, cos_add_pi, sin_add_pi]

theorem uv_lengths (ψ : ℝ) :
    (uT.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum =
      (vT.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum := by
  have h2π : wulffPolyDir (2 * π) = wulffPolyDir 0 := by simp [wulffPolyDir]
  simp only [uT, vT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2π, ite_self]
  ring

/-- The identification lemma applies to `uT` and `vT`. -/
example : ∃ c : ℝ × ℝ, convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) uT} =
    c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts (1, 0) vT} :=
  wulff_poly_hull_translate (0, 0) (1, 0) uT vT uT_angles vT_angles uT_closed uv_lengths

/-- Here the vertex sets coincide, so `c = 0` works. -/
example : {u | u ∈ wulffPolyVerts (0, 0) uT} = (0 : ℝ × ℝ) +ᵥ {u | u ∈ wulffPolyVerts (1, 0) vT} := by
  rw [uT_verts, vT_verts, zero_vadd]
  ext u
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- `wulff_walk_eq_hull_polygon` in literal form for the `2 × 2` square walk. -/
example : ∃ c : ℝ × ℝ, convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk} =
    c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) (wulffPolyDiagX sqT)} :=
  wulff_walk_eq_hull_translate (0, 0) (0, 0) sqT sqWalk sq_angles sq_nonneg sq_dirs sq_lengths
    sq_closed sq_eq (by rw [sq_walk_area]; norm_num)

end Coelestis.Surface.WulffHullTranslateTest
