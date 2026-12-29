import Coelestis.Surface.WulffHullAreaGap
import CoelestisTest.Surface.WulffRunFreeStability

/-!
# Tests for SF-09 · uniform Minkowski constants and the area-gap lemma

Directions `0, π/2, π, 3π/2` (`sqT`, lengths `2`) and the `2 × 2` square walk `sqWalk`
(`S = Q = 8`), reused from the round-20 tests. Checks:
* non-vacuity: the family hypotheses of `wulff_polygon_minkowski_stability_uniform` (`|xᵢ| ≤ 2`, `Q(x) ≥ 8`) hold for `sqT`, and
  the conclusions are obtained for the square walk;
* known answer `|conv(square walk)| = 4` and non-vacuity of the conditional assembly with `f = 0`;
* known answers for the area-gap lemma: `|[0,1]²| = 1`, `|[0,1] × [0,2]| = 2`, sup-norm diameter `2`,
  so the bound is `2 · 2 · √((2 − 1)/1) = 4`; it is applied to the corner `(0, 2)`.
-/

set_option autoImplicit false

open Real MeasureTheory

namespace Coelestis.Surface.WulffHullAreaGapTest

open Coelestis.Surface Coelestis.Surface.WulffRunFreeStabilityTest

theorem sq_xsum : wulffPolyXSum sqT = 0 :=
  (wulff_walk_area_le (0, 0) (0, 0) sqT sqWalk sq_angles sq_nonneg sq_dirs sq_lengths
    sq_closed).1

theorem sq_Q : wulffPolyMixed (wulffPolyDiagX sqT) = 8 := by
  rw [← wulffPolyShoelace_eq_mixed (0, 0) sqT sq_xsum, sq_area]

theorem sq_box : ∀ t ∈ sqT, |t.2.1| ≤ 2 := by
  intro t ht
  simp only [sqT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

theorem sq_box' : ∀ t ∈ sqT, |t.2.2| ≤ 2 := by
  intro t ht
  simp only [sqT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

theorem sq_diag : wulffPolyDiagY sqT = wulffPolyDiagX sqT := by
  simp [sqT, wulffPolyDiagX, wulffPolyDiagY]

theorem sq_ysum : wulffPolyYSum sqT = 0 := by
  have : wulffPolyYSum sqT = wulffPolyXSum sqT := by simp [sqT, wulffPolyXSum, wulffPolyYSum]
  rw [this, sq_xsum]

/-- Non-vacuity of `wulff_polygon_minkowski_stability_uniform`: `sqT` is in the family `|yᵢ| ≤ 2`, `Q(y) ≥ 8`, tested against itself. -/
example : ∃ c : ℝ, 0 < c ∧
    c * (sqT.map fun t => (wulffPolyMixed (wulffPolyDiagY sqT) * t.2.1 -
        wulffPolyMixed sqT * t.2.2) ^ 2).sum ≤
      wulffPolyMixed (wulffPolyDiagY sqT) *
        (wulffPolyMixed sqT ^ 2 - wulffPolyMixed (wulffPolyDiagX sqT) *
          wulffPolyMixed (wulffPolyDiagY sqT)) := by
  obtain ⟨c, hc, h⟩ := wulff_polygon_minkowski_stability_uniform (sqT.map Prod.fst) sq_angles 2 8
    (by norm_num)
  exact ⟨c, hc, h sqT rfl sq_box' sq_ysum (by rw [sq_diag, sq_Q]) sqT rfl sq_xsum⟩

/-- Non-vacuity of `wulff_walk_circumscribed_stability_uniform` on the square walk. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)), wulffPolyYSum Z = 0 ∧
    c * (Z.map fun t => (8 * t.2.2 - wulffPolyMixed Z * t.2.1) ^ 2).sum ≤
      8 * ((8 + sqT.length * (8 - 8) / 2) ^ 2 - wulffPolyShoelace w (wulffPolyEdgesY Z) * 8) := by
  obtain ⟨c, hc, h⟩ := wulff_walk_circumscribed_stability_uniform (sqT.map Prod.fst) sq_angles 2 8
    (by norm_num)
  obtain ⟨w, Z, -, -, hY, -, -, -, hineq⟩ := h sqT rfl sq_box (by rw [sq_Q])
    (0, 0) sqWalk sq_nonneg sq_dirs sq_lengths sq_closed (by rw [sq_walk_area]; norm_num)
  rw [sq_walk_area, sq_Q] at hineq
  exact ⟨c, hc, w, Z, hY, hineq⟩

/-- Non-vacuity of `wulff_walk_circumscribed_near_rearrangement_uniform` on the square walk (rearrangement started at the origin). -/
example : ∃ C : ℝ, 0 < C ∧ ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)), wulffPolyYSum Z = 0 ∧
    ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) (wulffPolyDiagX sqT)},
      ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z},
        ‖p - ((w - (wulffPolyMixed Z / 8) • ((0, 0) : ℝ × ℝ)) + (wulffPolyMixed Z / 8) • q)‖ ≤
          (Z.map fun t => |t.2.2 - wulffPolyMixed Z / 8 * t.2.1|).sum := by
  obtain ⟨C, hC, h⟩ :=
    wulff_walk_circumscribed_near_rearrangement_uniform (sqT.map Prod.fst) sq_angles 2 8
      (by norm_num)
  obtain ⟨w, Z, -, -, hY, -, -, -, hH⟩ := h sqT rfl sq_box (by rw [sq_Q])
    (0, 0) (0, 0) sqWalk sq_nonneg sq_dirs sq_lengths sq_closed (by rw [sq_walk_area]; norm_num)
  have := (hH _ _ (by rw [sq_Q]) rfl).2.2
  exact ⟨C, hC, w, Z, hY, this⟩

/-! ### The area-gap lemma on two rectangles -/

theorem vol_rect (a : ℝ) (ha : 0 ≤ a) :
    (volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) a)).toReal = a := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp [ENNReal.toReal_ofReal ha]

theorem rect_diam : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2,
    ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2, ‖p - q‖ ≤ 2 := by
  rintro p ⟨⟨hp1, hp2⟩, hp3, hp4⟩ q ⟨⟨hq1, hq2⟩, hq3, hq4⟩
  rw [Prod.norm_def]
  apply max_le
  · simp only [Prod.fst_sub, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith
  · simp only [Prod.snd_sub, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith

/-- Known answers: the area gap is `1`, the floor `1`, so the bound is `4`; it holds at `(0, 2)`. -/
example : ∃ k ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ‖((0 : ℝ), (2 : ℝ)) - k‖ ≤ 4 := by
  have h := convex_hausdorff_of_area_gap (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc 0 1).prod (convex_Icc 0 1)) ((convex_Icc 0 1).prod (convex_Icc 0 2))
    (Set.prod_mono le_rfl (Set.Icc_subset_Icc le_rfl (by norm_num))) 2 rect_diam
    (by rw [vol_rect 1 zero_le_one]; norm_num) (0, 2) ⟨⟨le_rfl, zero_le_one⟩, by norm_num, le_rfl⟩
  rw [vol_rect 1 zero_le_one, vol_rect 2 (by norm_num)] at h
  obtain ⟨k, hk, hk'⟩ := h
  refine ⟨k, hk, hk'.trans (le_of_eq ?_)⟩
  norm_num

/-! ### The conditional assembly on the square walk (floor `f = 0`) -/

theorem sq_pverts : wulffPolyVerts (0, 0) sqT = [(0, 0), (2, 0), (2, 2), (0, 2), (0, 0)] := by
  simp [sqT, wulffPolyVerts, wulffPolyDir, cos_add_pi, sin_add_pi]

theorem sq_ynonneg : ∀ t ∈ sqT, 0 ≤ t.2.2 := by
  intro t ht
  simp only [sqT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

theorem sq_areaY : wulffPolyShoelace (0, 0) (wulffPolyEdgesY sqT) = 8 := by
  rw [show wulffPolyEdgesY sqT = wulffPolyEdgesX sqT by simp [sqT, wulffPolyEdgesX, wulffPolyEdgesY],
    sq_area]

/-- Known answer: the vertex hull of the square walk has area `4`. -/
theorem sq_hull_vol :
    (volume (convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk})).toReal = 4 := by
  rw [sq_verts, ← sq_pverts, wulff_polygon_volume_eq (0, 0) sqT sq_angles sq_ynonneg sq_ysum
    (by rw [sq_areaY]; norm_num), sq_areaY, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Non-vacuity of the conditional assembly: the square walk satisfies the floor `S − 0 ≤ 2|K|`. -/
example : ∃ C : ℝ, 0 < C ∧ ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
    ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (0, 0) (wulffPolyDiagX sqT)},
      ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk},
        ‖k - ((w - (wulffPolyMixed Z / 8) • ((0, 0) : ℝ × ℝ)) + (wulffPolyMixed Z / 8) • q)‖ ≤
          (Z.map fun t => |t.2.2 - wulffPolyMixed Z / 8 * t.2.1|).sum +
            4 * (Z.map fun t => t.2.2).sum *
              Real.sqrt ((wulffPolyShoelace w (wulffPolyEdgesY Z) - (8 - 0)) / (8 - 0)) := by
  obtain ⟨C, hC, h⟩ := wulff_walk_hull_stable_of_area_floor sqT sq_angles
  obtain ⟨w, Z, -, -, -, hH⟩ := h (0, 0) (0, 0) sqWalk 0 sq_nonneg sq_dirs sq_lengths sq_closed
    (by rw [sq_walk_area]; norm_num) (by rw [sq_walk_area]; norm_num)
    (by rw [sq_walk_area, sq_hull_vol]; norm_num)
  have := (hH _ _ (by rw [sq_Q]) rfl).2.2
  rw [sq_walk_area] at this
  exact ⟨C, hC, w, Z, this⟩

end Coelestis.Surface.WulffHullAreaGapTest
