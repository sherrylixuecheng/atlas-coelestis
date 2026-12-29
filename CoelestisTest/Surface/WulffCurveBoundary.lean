import Coelestis.Surface.WulffCurveBoundary
import CoelestisTest.Surface.WulffCurveStability

/-!
# Tests for SF-09 · Wulff stability for curves: explicit dilation, boundary form, equality case

Fixtures (rounds 7, 15, 26): the centred square `W = [−1, 1]²` (`polyT` started at `(−1, −1)`,
`|W| = 4`, support numbers `1`), its walk `sqL` (energy `8`, `2A = 8`) and its C¹ boundary curve
`wulffPolyCurve` (`E_W = 8`, `2A = 8`, Lipschitz).
Checks:
* known answer for the helper geometry: the rotated vector `(b₂, −b₁)` of `b = (3, −2)` has sup norm
  `3`;
* `wulff_general_walk_boundary_stable` on `sqL` (`D = 8² − 8·8 = 0`, `λ = 1`): every vertex of the walk lies exactly on `c + ∂W`;
* `wulff_curve_boundary_stable_lipschitz` (hence `wulff_curve_boundary_stable` and `wulff_curve_boundary_stable_eps`) on the boundary curve (`D = 0`): with the explicit
  `λ = 8/(2·4)`, every point of the curve lies on `c + λ∂W`; all hypotheses hold together;
* `wulff_curve_equality_lipschitz` (hence SF-09.18) on the boundary curve: equality `E_W² = 2A·2|W|` holds, `λ = 1`, and
  the convex hull of the curve is exactly a translate of `W`.
-/

set_option autoImplicit false

open Real MeasureTheory Set

namespace Coelestis.Surface.WulffCurveBoundaryTest

open Coelestis.Surface

/-! ### Helper geometry -/

/-- Known answer: `‖(b₂, −b₁)‖ = ‖b‖ = 3` for `b = (3, −2)` (sup norm). -/
example : ‖(((3 : ℝ), (-2 : ℝ)).2, -((3 : ℝ), (-2 : ℝ)).1)‖ = 3 := by
  rw [wcb_rot_norm]
  norm_num [Prod.norm_def]

/-! ### Closed walks (`wulff_general_walk_boundary_stable`) -/

open WulffPolygonVolumeTest WulffConvexBodyTest WulffCurveSharpTest WulffCurveStabilityTest in
/-- `wulff_general_walk_boundary_stable` on the square walk against the centred square: `D = 0`, `λ = 1`, so every vertex of
the walk lies exactly on a translate of the frontier of `W`. -/
example : ∃ c : ℝ × ℝ, ∀ u ∈ wulffWalkVerts (-1, -1) sqL,
    ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}), u = c + q := by
  obtain ⟨K₂, -, h⟩ := wulff_general_walk_boundary_stable (-1, -1) polyT polyT_angles
    polyT_nonneg polyT_ysum sq_area_pos polyT_supp 8 8 (by norm_num)
  obtain ⟨c, -, -, h3⟩ := h (-1, -1) sqL sqL_nonneg WulffConvexBodyTest.sq_closed
    (by rw [sqL_energy]) (by rw [WulffConvexBodyTest.sq_area])
  refine ⟨c, fun u hu => ?_⟩
  obtain ⟨q, hq, huq⟩ := h3 u hu
  rw [sqL_energy, WulffConvexBodyTest.sq_area, polyT_area, show (8 : ℝ) / 8 = 1 by norm_num,
    one_smul, show (8 : ℝ) ^ 2 - 8 * 8 = 0 by norm_num, Real.sqrt_zero, mul_zero] at huq
  exact ⟨q, hq, sub_eq_zero.1 (norm_le_zero_iff.1 huq)⟩

/-! ### Curves (SF-09.18) -/

open WulffPolygonVolumeTest WulffCurveSharpTest WulffCurveStabilityTest in
/-- `wulff_curve_boundary_stable_lipschitz` on the boundary curve of `W` (`D = 8² − 8·(2·4) = 0`): with `λ = 8/(2·4)` every
point of the curve lies on `c + λ∂W`, with no `ε`. -/
example : ∃ c : ℝ × ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
    ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}),
      wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT) s = c + ((8 : ℝ) / (2 * 4)) • q := by
  obtain ⟨K₁, -, h⟩ := wulff_curve_boundary_stable_lipschitz (-1, -1) polyT polyT_angles
    polyT_nonneg polyT_ysum sq_area_pos polyT_supp 8 4 (by norm_num)
  obtain ⟨K, hlip⟩ := sq_curve_lip
  have hcl := (wulff_curve_polygon_eq (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    sq_area_pos).2.2.2.1
  obtain ⟨c, -, -, h3⟩ := h _ K hlip hcl (by rw [sq_curve_energy])
    (by rw [sq_curve_area]; norm_num)
  refine ⟨c, fun s hs => ?_⟩
  obtain ⟨q, hq, hsq⟩ := h3 s hs
  rw [sq_curve_energy, sq_curve_area, sq_vol, show (8 : ℝ) ^ 2 - 8 * (2 * 4) = 0 by norm_num,
    Real.sqrt_zero, mul_zero] at hsq
  exact ⟨q, hq, sub_eq_zero.1 (norm_le_zero_iff.1 hsq)⟩

open WulffPolygonVolumeTest WulffCurveSharpTest WulffCurveStabilityTest in
/-- `wulff_curve_equality_lipschitz` on the boundary curve of `W`: `E_W² = 64 = 2A·2|W|`, so the convex hull of the curve
is exactly a translate of `W` (`λ = 8/(2·4) = 1`). -/
example : ∃ c : ℝ × ℝ,
    convexHull ℝ (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT) '' Icc (0 : ℝ) 1) =
      (fun q => c + q) '' convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT} := by
  obtain ⟨K, hlip⟩ := sq_curve_lip
  have hcl := (wulff_curve_polygon_eq (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    sq_area_pos).2.2.2.1
  obtain ⟨c, hc, -⟩ := wulff_curve_equality_lipschitz (-1, -1) polyT polyT_angles polyT_nonneg
    polyT_ysum sq_area_pos polyT_supp _ K hlip hcl (by rw [sq_curve_area]; norm_num)
    (by rw [sq_curve_energy, sq_curve_area, sq_vol]; norm_num)
  refine ⟨c, ?_⟩
  rw [hc, sq_curve_energy, sq_vol, show (8 : ℝ) / (2 * 4) = 1 by norm_num]
  simp only [one_smul]

end Coelestis.Surface.WulffCurveBoundaryTest
