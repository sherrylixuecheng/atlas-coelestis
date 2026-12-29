import Coelestis.Surface.WulffCurveStability
import CoelestisTest.Surface.WulffLevelStrips
import CoelestisTest.Surface.WulffCurveAbsCont

/-!
# Tests for SF-09 · Wulff stability without side conditions, for general walks and for curves

Fixtures: the `2 × 2` square walk `sqWalk` with facet list `sqT` (`S = Q = 8`, rounds 20/22) and the
centred square `W = [−1, 1]²` (`polyT` started at `(−1, −1)`, `|W| = 4`) with its walk `sqL` and
its C¹ boundary curve `wulffPolyCurve` (rounds 7, 15).
Checks:
* known answers for the definitions: the four support numbers of the centred square are `1`, and
  the anisotropic energy of the square walk `sqL` against it is `8`;
* `wulff_walk_hull_stable_sqrt` on the square walk (`δ = 8 − 8 = 0`, no side condition `Q < 3S` needed): its vertex
  hull is exactly a translate of its convex rearrangement;
* `wulff_general_walk_hull_stable` on `sqL` against the centred square (`D = 8² − 8·8 = 0`, `λ = 8/8 = 1`): the vertex
  hull is exactly a translate of `W`; all hypotheses (positive support numbers, energy bound,
  area floor) hold together;
* `wulff_curve_hull_stable` and `wulff_curve_hull_stable_lipschitz` on the boundary curve of `W` (`E_W = 8`, `2A = 8`, `2|W| = 8`, `D = 0`):
  the curve is Lipschitz (C¹), so both apply, and the curve lies within `ε` of a translate and
  dilate of `W` for every `ε > 0`.
-/

set_option autoImplicit false

open Real MeasureTheory Set

namespace Coelestis.Surface.WulffCurveStabilityTest

open Coelestis.Surface

/-! ### Run-free stability without side conditions (`wulff_walk_hull_stable_sqrt`) -/

/-- `wulff_walk_hull_stable_sqrt` on the square walk: `δ = 0`, so the vertex hull is a translate of the convex
rearrangement (no `S > 0` or `Q < 3S` hypothesis is used). -/
example : ∃ c : ℝ × ℝ, ∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0)
    WulffRunFreeStabilityTest.sqWalk},
    ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0)
      (wulffPolyDiagX WulffRunFreeStabilityTest.sqT)}, k = c + q := by
  obtain ⟨K₀, -, h⟩ := wulff_walk_hull_stable_sqrt (WulffRunFreeStabilityTest.sqT.map Prod.fst)
    WulffRunFreeStabilityTest.sq_angles 2 8 (by norm_num)
  obtain ⟨c, h1, -⟩ := h WulffRunFreeStabilityTest.sqT rfl WulffHullAreaGapTest.sq_box
    (by rw [WulffHullAreaGapTest.sq_Q]) (0, 0) (0, 0) WulffRunFreeStabilityTest.sqWalk
    WulffRunFreeStabilityTest.sq_nonneg WulffRunFreeStabilityTest.sq_dirs
    WulffRunFreeStabilityTest.sq_lengths WulffRunFreeStabilityTest.sq_closed
  refine ⟨c, fun k hk => ?_⟩
  obtain ⟨q, hq, hkq⟩ := h1 k hk
  rw [WulffHullAreaGapTest.sq_Q, WulffRunFreeStabilityTest.sq_walk_area, sub_self,
    Real.sqrt_zero, mul_zero] at hkq
  exact ⟨q, hq, sub_eq_zero.1 (norm_le_zero_iff.1 hkq)⟩

/-! ### The centred square -/

open WulffPolygonVolumeTest in
theorem supp0 : wulffSupportFn (-1, -1) polyT 0 = 1 := by
  have h := wulff_support_fn_facet (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    [] [(π / 2, 2, 2), (π, 2, 2), (π / 2 + π, 2, 2)] (0, 2, 2) rfl
  rw [h]
  simp [wulffPolyYSum, wulffPolyDir, wulffPolyCross]

open WulffPolygonVolumeTest in
theorem supp1 : wulffSupportFn (-1, -1) polyT (π / 2) = 1 := by
  have h := wulff_support_fn_facet (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    [(0, 2, 2)] [(π, 2, 2), (π / 2 + π, 2, 2)] (π / 2, 2, 2) rfl
  rw [h]
  simp [wulffPolyYSum, wulffPolyDir, wulffPolyCross]
  norm_num

open WulffPolygonVolumeTest in
theorem supp2 : wulffSupportFn (-1, -1) polyT π = 1 := by
  have h := wulff_support_fn_facet (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    [(0, 2, 2), (π / 2, 2, 2)] [(π / 2 + π, 2, 2)] (π, 2, 2) rfl
  rw [h]
  simp [wulffPolyYSum, wulffPolyDir, wulffPolyCross]
  norm_num

open WulffPolygonVolumeTest in
theorem supp3 : wulffSupportFn (-1, -1) polyT (π / 2 + π) = 1 := by
  have h := wulff_support_fn_facet (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    [(0, 2, 2), (π / 2, 2, 2), (π, 2, 2)] [] (π / 2 + π, 2, 2) rfl
  rw [h]
  simp [wulffPolyYSum, wulffPolyDir, wulffPolyCross, cos_add_pi, sin_add_pi]

open WulffPolygonVolumeTest in
/-- `0 ∈ interior W`: all four support numbers are positive. -/
theorem polyT_supp : ∀ t ∈ polyT, 0 < wulffSupportFn (-1, -1) polyT t.1 := by
  intro t ht
  simp only [polyT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · show 0 < wulffSupportFn (-1, -1) polyT 0; rw [supp0]; norm_num
  · show 0 < wulffSupportFn (-1, -1) polyT (π / 2); rw [supp1]; norm_num
  · show 0 < wulffSupportFn (-1, -1) polyT π; rw [supp2]; norm_num
  · show 0 < wulffSupportFn (-1, -1) polyT (π / 2 + π); rw [supp3]; norm_num

open WulffPolygonVolumeTest WulffConvexBodyTest in
/-- Known answer: the anisotropic energy of the square walk against the centred square is `8`. -/
theorem sqL_energy : wulffWalkCrystEnergy (-1, -1) polyT sqL = 8 := by
  simp only [wulffWalkCrystEnergy, sqL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    supp0, supp1, supp2, supp3]
  norm_num

/-! ### General walks (`wulff_general_walk_hull_stable`) -/

open WulffPolygonVolumeTest WulffConvexBodyTest WulffCurveSharpTest in
/-- `wulff_general_walk_hull_stable` on the square walk against the centred square: `D = 0` and `λ = 1`, so the vertex hull
is exactly a translate of `W`. -/
example : ∃ c : ℝ × ℝ, ∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts (-1, -1) sqL},
    ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}, k = c + q := by
  obtain ⟨K₁, -, h⟩ := wulff_general_walk_hull_stable (-1, -1) polyT polyT_angles polyT_nonneg
    polyT_ysum sq_area_pos polyT_supp 8 8 (by norm_num)
  obtain ⟨c, h1, -⟩ := h (-1, -1) sqL sqL_nonneg WulffConvexBodyTest.sq_closed
    (by rw [sqL_energy]) (by rw [WulffConvexBodyTest.sq_area])
  refine ⟨c, fun k hk => ?_⟩
  obtain ⟨q, hq, hkq⟩ := h1 k hk
  rw [sqL_energy, WulffConvexBodyTest.sq_area, polyT_area, show (8 : ℝ) / 8 = 1 by norm_num,
    one_smul, show (8 : ℝ) ^ 2 - 8 * 8 = 0 by norm_num, Real.sqrt_zero, mul_zero] at hkq
  exact ⟨q, hq, sub_eq_zero.1 (norm_le_zero_iff.1 hkq)⟩

/-! ### Curves (`wulff_curve_hull_stable`, `wulff_curve_hull_stable_lipschitz`) -/

open WulffPolygonVolumeTest WulffCurveSharpTest in
/-- The boundary curve of the centred square is Lipschitz on `[0, 1]`. -/
theorem sq_curve_lip : ∃ K : NNReal,
    LipschitzOnWith K (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT)) (Icc 0 1) := by
  obtain ⟨hc, hd, hv, -⟩ :=
    wulff_curve_polygon_eq (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum sq_area_pos
  exact wcl_lipschitzOn_of_C1 _ _ hc hd hv

open WulffPolygonVolumeTest WulffCurveSharpTest in
/-- `wulff_curve_hull_stable` on the boundary curve of `W` (`D = 8² − 8·8 = 0`): for every `ε > 0` the curve lies
within `ε` of a translate and dilate of `W`. -/
example (ε : ℝ) (hε : 0 < ε) : ∃ (c : ℝ × ℝ) (lam : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
    ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT},
      ‖wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT) s - (c + lam • q)‖ ≤ ε := by
  obtain ⟨K₁, -, h⟩ := wulff_curve_hull_stable (-1, -1) polyT polyT_angles polyT_nonneg
    polyT_ysum sq_area_pos polyT_supp 8 4 (by norm_num)
  obtain ⟨K, hlip⟩ := sq_curve_lip
  obtain ⟨h1, h2⟩ := wca_absCont_of_lipschitz hlip
  have hcl := (wulff_curve_polygon_eq (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    sq_area_pos).2.2.2.1
  obtain ⟨c, lam, hc1, -⟩ := h _ h1 h2 hcl (by rw [sq_curve_energy])
    (by rw [sq_curve_area]; norm_num) ε hε
  refine ⟨c, lam, fun s hs => ?_⟩
  obtain ⟨q, hq, hsq⟩ := hc1 s hs
  rw [sq_curve_energy, sq_curve_area, sq_vol, show (8 : ℝ) ^ 2 - 8 * (2 * 4) = 0 by norm_num,
    Real.sqrt_zero, mul_zero, zero_add] at hsq
  exact ⟨q, hq, hsq⟩

open WulffPolygonVolumeTest WulffCurveSharpTest in
/-- Non-vacuity of `wulff_curve_hull_stable_lipschitz` (Lipschitz form) on the same curve. -/
example : ∃ (c : ℝ × ℝ) (lam : ℝ), ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT},
    ∃ k ∈ convexHull ℝ (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT) '' Icc (0 : ℝ) 1),
      ‖k - (c + lam • q)‖ ≤ 1 := by
  obtain ⟨K₁, -, h⟩ := wulff_curve_hull_stable_lipschitz (-1, -1) polyT polyT_angles polyT_nonneg
    polyT_ysum sq_area_pos polyT_supp 8 4 (by norm_num)
  obtain ⟨K, hlip⟩ := sq_curve_lip
  have hcl := (wulff_curve_polygon_eq (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    sq_area_pos).2.2.2.1
  obtain ⟨c, lam, -, hc2⟩ := h _ K hlip hcl (by rw [sq_curve_energy])
    (by rw [sq_curve_area]; norm_num) 1 one_pos
  refine ⟨c, lam, fun q hq => ?_⟩
  obtain ⟨k, hk, hkq⟩ := hc2 q hq
  rw [sq_curve_energy, sq_curve_area, sq_vol, show (8 : ℝ) ^ 2 - 8 * (2 * 4) = 0 by norm_num,
    Real.sqrt_zero, mul_zero, zero_add] at hkq
  exact ⟨k, hk, hkq⟩

end Coelestis.Surface.WulffCurveStabilityTest
