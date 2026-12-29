import Coelestis.Surface.WulffConvexBody

/-!
# Tests for SF-09 · Wulff inequality for a general Wulff shape

Wulff shape: the closed unit ball of the sup norm on `ℝ × ℝ`, i.e. the square `[-1, 1]²`, given as
a set (not as a polygon). Known answers:
* the hypotheses hold (bounded, `0` in the interior);
* its support function is `h(ψ) = |sin ψ| + |cos ψ|`; at `π/4` it is `√2`;
* the `2 × 2` square walk `(-1,-1) → (1,-1) → (1,1) → (-1,1)` is closed with shoelace sum `8`
  and energy `8`, and the theorem gives `8 · (2 · wulffOuterArea B) ≤ 64`, i.e. the outer polygonal
  area of the unit square is at most `4` (its true area).
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffConvexBodyTest

open Coelestis.Surface

/-- The square `[-1, 1]²` as the closed unit ball of the sup norm. -/
noncomputable def unitBall : Set (ℝ × ℝ) := Metric.closedBall 0 1

/-- The `2 × 2` square as a walk `(angle, length)`. -/
noncomputable def sqL : List (ℝ × ℝ) := [(0, 2), (π / 2, 2), (π, 2), (π / 2 + π, 2)]

theorem ball_bdd : Bornology.IsBounded unitBall := Metric.isBounded_closedBall

theorem ball_int : (0 : ℝ × ℝ) ∈ interior unitBall :=
  Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)

/-- Support function of the square: `|sin ψ| + |cos ψ|`, attained at a corner. -/
theorem ball_supp (ψ : ℝ) : wulffSetSupport unitBall ψ = |sin ψ| + |cos ψ| := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨(if 0 ≤ sin ψ then 1 else -1, if 0 ≤ cos ψ then -1 else 1), ?_, ?_⟩
    · simp only [unitBall, Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      split_ifs <;> simp
    · show (if 0 ≤ sin ψ then (1 : ℝ) else -1) * sin ψ -
          (if 0 ≤ cos ψ then (-1 : ℝ) else 1) * cos ψ = |sin ψ| + |cos ψ|
      split_ifs with h1 h2 h2
      · rw [abs_of_nonneg h1, abs_of_nonneg h2]; ring
      · rw [abs_of_nonneg h1, abs_of_neg (not_le.mp h2)]; ring
      · rw [abs_of_neg (not_le.mp h1), abs_of_nonneg h2]; ring
      · rw [abs_of_neg (not_le.mp h1), abs_of_neg (not_le.mp h2)]; ring
  · rintro _ ⟨p, hp, rfl⟩
    simp only [unitBall, Metric.mem_closedBall, dist_zero_right] at hp
    have h1 : |p.1| ≤ 1 := le_trans (by simpa using norm_fst_le p) hp
    have h2 : |p.2| ≤ 1 := le_trans (by simpa using norm_snd_le p) hp
    show p.1 * sin ψ - p.2 * cos ψ ≤ |sin ψ| + |cos ψ|
    have e1 : p.1 * sin ψ ≤ |sin ψ| := le_trans (le_abs_self _)
      (by rw [abs_mul]; nlinarith [abs_nonneg (sin ψ), abs_nonneg p.1])
    have e2 : -(p.2 * cos ψ) ≤ |cos ψ| := le_trans (neg_le_abs _)
      (by rw [abs_mul]; nlinarith [abs_nonneg (cos ψ), abs_nonneg p.2])
    linarith

/-- At the diagonal direction `π/4` the support function is `√2` (corner `(1, −1)`). -/
example : wulffSetSupport unitBall (π / 4) = √2 := by
  rw [ball_supp, sin_pi_div_four, cos_pi_div_four, abs_of_pos (by positivity)]
  ring

theorem sq_closed : wulffWalkSum sqL = 0 := by
  simp [sqL, wulffWalkSum, wulffWalkEdges, wulffWalkVec, wulffPolyDir, cos_add_pi, sin_add_pi,
    Prod.ext_iff]

theorem sq_area : wulffPolyShoelace (-1, -1) (wulffWalkEdges sqL) = 8 := by
  simp [sqL, wulffWalkEdges, wulffWalkVec, wulffPolyShoelace, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

theorem sq_energy : wulffWalkSetEnergy unitBall sqL = 8 := by
  simp only [wulffWalkSetEnergy, sqL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ball_supp]
  simp [cos_add_pi, sin_add_pi]
  norm_num

/-- The theorem applied to the square walk: the outer polygonal area of `[-1, 1]²` is at most `4`. -/
example : wulffOuterArea unitBall ≤ 4 := by
  have h := wulff_body_energy_sq unitBall ball_bdd ball_int (-1, -1) sqL
    (by intro e he; simp only [sqL, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> norm_num) sq_closed
  rw [sq_area, sq_energy] at h
  linarith

/-- A circumscribed polygon exists for the square walk's directions. -/
example : ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)), unitBall ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
    0 < wulffPolyShoelace w (wulffPolyEdgesY T) := by
  obtain ⟨w, T, -, -, -, hpos, hsub, -⟩ := wulff_body_circumscribed unitBall ball_bdd ball_int sqL
  exact ⟨w, T, hsub, hpos⟩

end Coelestis.Surface.WulffConvexBodyTest
