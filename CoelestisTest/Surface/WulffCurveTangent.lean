import Coelestis.Surface.WulffCurveTangent
import CoelestisTest.Surface.WulffCurveBoundary

/-!
# Tests for SF-09 · Equality case for curves: tangent statement and facet lengths

Fixtures (rounds 7, 15, 26, 27): the centred square `W = [−1, 1]²` (`polyT` started at `(−1, −1)`,
`|W| = 4`, support numbers `1`) and its C¹ boundary curve `wulffPolyCurve` (`E_W = 8`, `2A = 8`,
Lipschitz, `λ = 1`).
Checks:
* known answers for the helper geometry: `⟨r d(φ), d(φ)⟩ = r` and `d(α) × d(β) = sin(β − α)`;
* `wulff_curve_equality_tangent_lipschitz` (hence `wulff_curve_equality_tangent`) on the boundary curve: all hypotheses hold together, and the bottom
  facet is traversed with total speed `λ · 2 = 2`, its edge length;
* `wulff_curve_equality_support` on the boundary curve: at almost every time `p × γ' ≤ γ × γ'` on `c + W`;
* counterexample to the boundary rate `O(D)` (round 28 target 2): for the rectangle walks
  `2(1 + a) × 2(1 − a)` against the square (`E = 8`, `S = 8(1 − a²)`, `D = 64a²`, `λ = 1`) no
  constant `K` puts every vertex within `K·D` of `c + λ∂W`; the two left and right vertices are
  `2 + 2a` apart horizontally while `W` has width `2`, so the bound needs `2a ≤ 2KD = 128Ka²`.
-/

set_option autoImplicit false

open Real MeasureTheory Set

namespace Coelestis.Surface.WulffCurveTangentTest

open Coelestis.Surface

/-! ### Helper geometry -/

/-- Known answer: `⟨3 d(π/3), d(π/3)⟩ = 3`. -/
example : ((3 : ℝ) • wulffPolyDir (π / 3)).1 * Real.cos (π / 3) +
    ((3 : ℝ) • wulffPolyDir (π / 3)).2 * Real.sin (π / 3) = 3 :=
  wct_dot_dir 3 (π / 3)

/-- Known answer: `d(0) × d(π/2) = sin(π/2) = 1`. -/
example : wulffPolyCross (wulffPolyDir 0) (wulffPolyDir (π / 2)) = 1 := by
  rw [wct_cross_dir, sub_zero, Real.sin_pi_div_two]

/-! ### Curves (`wulff_curve_equality_support`, `wulff_curve_equality_tangent`, `wulff_curve_equality_tangent_lipschitz`) -/

open WulffPolygonVolumeTest WulffCurveSharpTest WulffCurveStabilityTest in
/-- `wulff_curve_equality_tangent_lipschitz` on the boundary curve of the centred square (`D = 0`, `λ = 8/(2·4) = 1`): the bottom
facet (start vertex `(−1, −1)`, direction `0`, length `2`) is traversed with total speed `2`. -/
example : ∃ c : ℝ × ℝ,
    ∫ τ in (0 : ℝ)..1, Set.indicator
      {τ | ∃ s ∈ Ioo (0 : ℝ) 1, wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT) τ =
        c + (1 : ℝ) • (((-1, -1) : ℝ × ℝ) + wulffPolyYSum [] + (s * 2) • wulffPolyDir 0)}
      (fun τ => (deriv (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT)) τ).1 * Real.cos 0 +
        (deriv (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT)) τ).2 * Real.sin 0) τ = 2 := by
  obtain ⟨K, hlip⟩ := sq_curve_lip
  have hcl := (wulff_curve_polygon_eq (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    sq_area_pos).2.2.2.1
  obtain ⟨c, -, -, -, -, hlen⟩ := wulff_curve_equality_tangent_lipschitz (-1, -1) polyT
    polyT_angles polyT_nonneg polyT_ysum sq_area_pos polyT_supp _ K hlip hcl
    (by rw [sq_curve_area]; norm_num) (by rw [sq_curve_energy, sq_curve_area, sq_vol]; norm_num)
  have h := hlen [] (0, 2, 2) [(π / 2, 2, 2), (π, 2, 2), (π / 2 + π, 2, 2)] rfl
  rw [sq_curve_energy, sq_vol, show (8 : ℝ) / (2 * 4) = 1 by norm_num, one_mul] at h
  exact ⟨c, h⟩

open WulffPolygonVolumeTest WulffCurveSharpTest WulffCurveStabilityTest in
/-- `wulff_curve_equality_support` on the boundary curve of the centred square: at almost every time the tangent line
supports `c + W`. -/
example : ∃ c : ℝ × ℝ, ∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 →
    ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT},
      wulffPolyCross (c + q) (deriv (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT)) τ) ≤
        wulffPolyCross (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT) τ)
          (deriv (wulffPolyCurve (-1, -1) (wulffPolyEdgesY polyT)) τ) := by
  obtain ⟨K, hlip⟩ := sq_curve_lip
  have hcl := (wulff_curve_polygon_eq (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    sq_area_pos).2.2.2.1
  obtain ⟨h1, h2⟩ := wca_absCont_of_lipschitz hlip
  obtain ⟨c, -, -, h⟩ := wulff_curve_equality_support (-1, -1) polyT polyT_angles polyT_nonneg
    polyT_ysum sq_area_pos polyT_supp _ h1 h2 hcl (by rw [sq_curve_area]; norm_num)
    (by rw [sq_curve_energy, sq_curve_area, sq_vol]; norm_num)
  rw [sq_curve_energy, sq_vol, show (8 : ℝ) / (2 * 4) = 1 by norm_num] at h
  simp only [one_smul] at h
  exact ⟨c, h⟩

/-! ### Counterexample: no boundary rate `O(D)` -/

/-- The `2(1 + a) × 2(1 − a)` rectangle as a walk. -/
noncomputable def rectL (a : ℝ) : List (ℝ × ℝ) :=
  [(0, 2 * (1 + a)), (π / 2, 2 * (1 - a)), (π, 2 * (1 + a)), (π / 2 + π, 2 * (1 - a))]

theorem rect_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) : ∀ e ∈ rectL a, 0 ≤ e.2 := by
  intro e he
  simp only [rectL, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith

theorem rect_closed (a : ℝ) : wulffWalkSum (rectL a) = 0 := by
  simp [rectL, wulffWalkSum, wulffWalkEdges, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi,
    Prod.ext_iff]

theorem rect_area (a : ℝ) :
    wulffPolyShoelace (-1 - a, -1 + a) (wulffWalkEdges (rectL a)) = 8 * (1 - a ^ 2) := by
  simp [rectL, wulffWalkEdges, wulffWalkVec, wulffPolyShoelace, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  ring

open WulffPolygonVolumeTest WulffCurveStabilityTest in
theorem rect_energy (a : ℝ) : wulffWalkCrystEnergy (-1, -1) polyT (rectL a) = 8 := by
  simp only [wulffWalkCrystEnergy, rectL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    supp0, supp1, supp2, supp3]
  ring

open WulffPolygonVolumeTest in
/-- The square `W` lies in the vertical strip `|q₁| ≤ 1`. -/
theorem sq_strip : ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT},
    -1 ≤ q.1 ∧ q.1 ≤ 1 := by
  have hconv : Convex ℝ ((LinearMap.fst ℝ ℝ ℝ) ⁻¹' Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).linear_preimage _
  intro q hq
  refine convexHull_min ?_ hconv hq
  intro u hu
  simp only [Set.mem_setOf_eq, polyT, wulffPolyVerts, List.mem_cons, List.not_mem_nil,
    or_false] at hu
  simp only [Set.mem_preimage, LinearMap.fst_apply, Set.mem_Icc]
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    simp [wulffPolyDir, cos_add_pi] <;> norm_num

open WulffPolygonVolumeTest in
/-- **No boundary rate `O(D)` (round 28, target 2).** For the centred square, `wulff_general_walk_boundary_stable`'s boundary
clause fails with `√D` replaced by `D`: no constant `K` puts every vertex of every closed walk with
`E_W ≤ 8` and `S ≥ 4` within `K·D` of `c + λ∂W` (the rectangle walks `2(1 + a) × 2(1 − a)` have
`D = 64a²` but a vertex at distance `≥ a` from every translate of `λW`, `λ = 1`). -/
example : ¬ ∃ K : ℝ, ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
    wulffWalkSum L = 0 → wulffWalkCrystEnergy (-1, -1) polyT L ≤ 8 →
    4 ≤ wulffPolyShoelace v (wulffWalkEdges L) →
    ∃ c : ℝ × ℝ, ∀ u ∈ wulffWalkVerts v L,
      ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}),
        ‖u - (c + (wulffWalkCrystEnergy (-1, -1) polyT L /
            wulffPolyShoelace (-1, -1) (wulffPolyEdgesY polyT)) • q)‖ ≤
          K * (wulffWalkCrystEnergy (-1, -1) polyT L ^ 2 -
            wulffPolyShoelace v (wulffWalkEdges L) *
              wulffPolyShoelace (-1, -1) (wulffPolyEdgesY polyT)) := by
  rintro ⟨K, hK⟩
  set a : ℝ := min (1 / 4) (1 / (128 * (|K| + 1))) with ha_def
  have hK1 : 0 < |K| + 1 := by positivity
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha4 : a ≤ 1 / 4 := min_le_left _ _
  have haK : a * (128 * (|K| + 1)) ≤ 1 := by
    have := min_le_right (1 / 4 : ℝ) (1 / (128 * (|K| + 1)))
    rw [← ha_def, le_div_iff₀ (by positivity)] at this
    exact this
  obtain ⟨c, hc⟩ := hK (-1 - a, -1 + a) (rectL a) (rect_nonneg a ha0.le (by linarith)) (rect_closed a)
    (by rw [rect_energy]) (by rw [rect_area]; nlinarith)
  rw [rect_energy, rect_area, polyT_area, show (8 : ℝ) / 8 = 1 by norm_num] at hc
  simp only [one_smul] at hc
  have hclosed : IsClosed (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}) :=
    ((wulffPolyVerts (-1, -1) polyT).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hstrip : ∀ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}),
      -1 ≤ q.1 ∧ q.1 ≤ 1 := fun q hq =>
    sq_strip q (by have := frontier_subset_closure hq; rwa [hclosed.closure_eq] at this)
  have hu1 : ((-1 - a, -1 + a) : ℝ × ℝ) ∈ wulffWalkVerts (-1 - a, -1 + a) (rectL a) := by
    simp [rectL, wulffWalkVerts]
  have hu2 : ((-1 - a, -1 + a) : ℝ × ℝ) + wulffWalkVec (0, 2 * (1 + a)) ∈
      wulffWalkVerts (-1 - a, -1 + a) (rectL a) := by
    simp only [rectL, wulffWalkVerts]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨q1, hq1, h1⟩ := hc _ hu1
  obtain ⟨q2, hq2, h2⟩ := hc _ hu2
  have n1 := (norm_fst_le _).trans h1
  have n2 := (norm_fst_le _).trans h2
  rw [Real.norm_eq_abs] at n1 n2
  have e1 := abs_le.1 n1
  have e2 := abs_le.1 n2
  have s1 := hstrip q1 hq1
  have s2 := hstrip q2 hq2
  simp only [wulffWalkVec, wulffPolyDir, Real.cos_zero, Real.sin_zero, Prod.fst_sub,
    Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one] at e1 e2
  have hD : (8 : ℝ) ^ 2 - 8 * (1 - a ^ 2) * 8 = 64 * a ^ 2 := by ring
  rw [hD] at e1 e2
  have hKa : K * (64 * a ^ 2) ≤ |K| * (64 * a ^ 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have h2a : 2 * a ≤ 2 * (|K| * (64 * a ^ 2)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left haK ha0.le, abs_nonneg K]

end Coelestis.Surface.WulffCurveTangentTest
