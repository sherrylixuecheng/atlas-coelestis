import Coelestis.Surface.WulffWindingNumber
import CoelestisTest.Surface.WulffHullAreaGap

/-!
# Tests for SF-09 · winding number of a closed polygonal path and the hull area floor

Paths: the unit square `[(0,0), (1,0), (1,1), (0,1), (0,0)]` counterclockwise and clockwise, and
traversed twice; the `2 × 2` square walk `sqWalk` of the round-20 tests (`S = Q = 8`, `|K| = 4`).
Checks:
* known answers: winding number `1` inside the counterclockwise unit square, `−1` for the clockwise
  one, `2` for the doubly traversed one, `0` outside, and `0` on the vertical line through two
  vertices outside the square (the half-open convention);
* known answer: on the square walk `w² = w` everywhere, so `2 ∫ w² = 2 ∫ w = S = 8 = Q(x)` (the
  winding inequality holds with equality, as for every convex walk);
* non-vacuity: the hypotheses of the closed-path theorems hold for the unit square; the
  level-set energy criterion applies to the square walk with `Q = 8`, `E⁺₀ = 8`; and the
  winding-conditional hull stability applies to the square walk (`Q = 8 < 3S = 24`), giving the
  floor `S − δ/2 = 8 ≤ 2|K| = 8`; the uniform conditional assembly applies with `f = 0`.
-/

set_option autoImplicit false

open Real MeasureTheory

namespace Coelestis.Surface.WulffWindingNumberTest

open Coelestis.Surface Coelestis.Surface.WulffRunFreeStabilityTest
  Coelestis.Surface.WulffHullAreaGapTest

/-- The unit square, counterclockwise, as a closed path. -/
noncomputable def unitSq : List (ℝ × ℝ) := [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)]

/-- Known answer: winding number `1` at the centre of the counterclockwise unit square. -/
example : wulffWinding unitSq (1 / 2, 1 / 2) = 1 := by
  norm_num [unitSq, wulffWinding, wulffEdgeCrossing, wulffEdgeHeight]

/-- Known answer: winding number `−1` for the clockwise unit square. -/
example : wulffWinding unitSq.reverse (1 / 2, 1 / 2) = -1 := by
  norm_num [unitSq, wulffWinding, wulffEdgeCrossing, wulffEdgeHeight]

/-- Known answer: winding number `2` for the unit square traversed twice. -/
example : wulffWinding [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0), (1, 0), (1, 1), (0, 1), (0, 0)]
    (1 / 2, 1 / 2) = 2 := by
  norm_num [wulffWinding, wulffEdgeCrossing, wulffEdgeHeight]

/-- Known answers: winding number `0` outside (to the right, and below on the line `x = 0`
through two vertices). -/
example : wulffWinding unitSq (2, 1 / 2) = 0 ∧ wulffWinding unitSq (0, -1) = 0 := by
  norm_num [unitSq, wulffWinding, wulffEdgeCrossing, wulffEdgeHeight]

/-- Non-vacuity: the unit square is a closed path (hypothesis of `wulff_winding_eventually_eq`, `wulff_winding_eq_zero_of_not_mem_hull`, `wulff_winding_level_sets`, `wulff_winding_sq_le_of_level_energies`). -/
theorem unitSq_closed : [((1 : ℝ), (0 : ℝ)), (1, 1), (0, 1), (0, 0)].getLastD (0, 0) = (0, 0) := by
  simp

/-- `wulff_winding_eq_zero_of_not_mem_hull` on the unit square: zero at a point off the hull. -/
example : wulffWinding ((0, 0) :: [(1, 0), (1, 1), (0, 1), (0, 0)]) (3, 3) = 0 := by
  apply wulff_winding_eq_zero_of_not_mem_hull (0, 0) _ unitSq_closed
  intro h
  have hsub : convexHull ℝ {u | u ∈ ((0 : ℝ), (0 : ℝ)) :: [(1, 0), (1, 1), (0, 1), (0, 0)]} ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    refine convexHull_min ?_ ((convex_Icc 0 1).prod (convex_Icc 0 1))
    intro u hu
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have := hsub h
  norm_num at this

/-! ### The square walk -/

theorem sq_vertsW : wulffWalkVerts (0, 0) sqWalk = [(0, 0), (2, 0), (2, 2), (0, 2), (0, 0)] :=
  sq_verts

/-- Known answer: on the `2 × 2` square walk the winding number is `0` or `1`, so `w² = w`. -/
theorem sq_wind_sq (p : ℝ × ℝ) :
    (wulffWinding (wulffWalkVerts (0, 0) sqWalk) p : ℝ) ^ 2 =
      wulffWinding (wulffWalkVerts (0, 0) sqWalk) p := by
  rw [sq_vertsW]
  simp only [wulffWinding, wulffEdgeCrossing, wulffEdgeHeight, List.tail_cons, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  rcases lt_or_ge p.1 0 with h1 | h1 <;> rcases lt_or_ge p.1 2 with h2 | h2 <;>
    rcases lt_or_ge p.2 0 with h3 | h3 <;> rcases lt_or_ge p.2 2 with h4 | h4 <;>
    simp [h1, h2, h3, h4, not_le.2, not_lt.2] <;> linarith

/-- Known answer: `2 ∫ w² = S = 8` on the square walk. -/
theorem sq_wind_int : 2 * (∫ p, (wulffWinding (wulffWalkVerts (0, 0) sqWalk) p : ℝ) ^ 2) = 8 := by
  have h := (wulff_walk_winding_integral (0, 0) sqWalk sq_closed).2
  rw [sq_walk_area] at h
  simp only [sq_wind_sq]
  exact h

/-- The winding number of the square walk takes only the values `0` and `1`. -/
theorem sq_wind_01 (p : ℝ × ℝ) :
    wulffWinding ((0, 0) :: [(2, 0), (2, 2), (0, 2), (0, 0)]) p = 0 ∨
      wulffWinding ((0, 0) :: [(2, 0), (2, 2), (0, 2), (0, 0)]) p = 1 := by
  have h := sq_wind_sq p
  rw [sq_vertsW] at h
  set n := wulffWinding ((0, 0) :: [(2, 0), (2, 2), (0, 2), (0, 0)]) p
  have h' : (n : ℝ) * ((n : ℝ) - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h' with h0 | h1
  · left; exact_mod_cast h0
  · right; have : (n : ℝ) = 1 := by linarith
    exact_mod_cast this

/-- Non-vacuity of `wulff_winding_sq_le_of_level_energies` on the square walk: `Q = 8`, `E⁺₀ = 8`, all other energies `0`
(the level sets `{w ≥ 2}`, `{w ≤ −1}` are empty and `|{w ≥ 1}| ≤ |K| = 4`). -/
example : 2 * (∫ p, (wulffWinding ((0, 0) :: [(2, 0), (2, 2), (0, 2), (0, 0)]) p : ℝ) ^ 2) ≤ 8 := by
  have hK : (volume (convexHull ℝ {u | u ∈ ((0 : ℝ), (0 : ℝ)) ::
      [(2, 0), (2, 2), (0, 2), (0, 0)]})).toReal = 4 := by
    rw [← sq_vertsW]; exact sq_hull_vol
  have hcl : [((2 : ℝ), (0 : ℝ)), (2, 2), (0, 2), (0, 0)].getLastD (0, 0) = (0, 0) := by simp
  obtain ⟨hsets, -, -⟩ := wulff_winding_level_sets (0, 0) _ hcl
  have hKc : IsCompact (convexHull ℝ {u | u ∈ ((0 : ℝ), (0 : ℝ)) ::
      [(2, 0), (2, 2), (0, 2), (0, 0)]}) :=
    (List.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)
  have hempty : ∀ j : ℕ, {p | wulffWinding ((0, 0) :: [(2, 0), (2, 2), (0, 2), (0, 0)]) p ≤
      -((j : ℤ) + 1)} = ∅ := fun j => by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rcases sq_wind_01 p with h | h <;> omega
  have hempty' : ∀ j : ℕ, 1 ≤ j → {p | (j : ℤ) + 1 ≤
      wulffWinding ((0, 0) :: [(2, 0), (2, 2), (0, 2), (0, 0)]) p} = ∅ := fun j hj => by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rcases sq_wind_01 p with h | h <;> omega
  refine wulff_winding_sq_le_of_level_energies (0, 0) _ hcl 8 (by norm_num)
    (fun j => if j = 0 then 8 else 0) (fun _ => 0) (fun j hj => ?_) ?_
  · rw [hempty j]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h1 : (volume {p | ((0 : ℕ) : ℤ) + 1 ≤
          wulffWinding ((0, 0) :: [(2, 0), (2, 2), (0, 2), (0, 0)]) p}).toReal ≤ 4 := by
        rw [← hK]
        exact ENNReal.toReal_mono hKc.measure_lt_top.ne
          (measure_mono (hsets (((0 : ℕ) : ℤ) + 1) (by norm_num)).2.2.1)
      refine ⟨by norm_num, le_rfl, ?_, by simp⟩
      rw [ite_eq_left rfl]
      nlinarith
    · rw [hempty' j hj0]
      simp [Nat.pos_iff_ne_zero.1 hj0]
  · simp

/-- `wulff_walk_hull_floor_of_winding` on the square walk: `3 S = 24 ≤ 2 ∫ w² + 4|K| = 8 + 16`. -/
example : 3 * wulffPolyShoelace (0, 0) (wulffWalkEdges sqWalk) ≤
    2 * (∫ p, (wulffWinding (wulffWalkVerts (0, 0) sqWalk) p : ℝ) ^ 2) +
      4 * (volume (convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk})).toReal :=
  (wulff_walk_hull_floor_of_winding (0, 0) sqWalk sq_closed).2

/-- Non-vacuity of the winding-conditional hull stability on the square walk: the hypotheses
`Q < 3S` and `2 ∫ w² ≤ Q` hold (`8 < 24`, `8 ≤ 8`), giving the floor `S − δ/2 ≤ 2|K|`. -/
example : 8 - (8 - 8) / 2 ≤
    2 * (volume (convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk})).toReal := by
  obtain ⟨C, -, h⟩ := wulff_walk_hull_stable_of_winding_ineq (sqT.map Prod.fst) sq_angles 2 8
    (by norm_num)
  have := (h sqT rfl sq_box (by rw [sq_Q]) (0, 0) (0, 0) sqWalk sq_nonneg sq_dirs sq_lengths
    sq_closed (by rw [sq_walk_area]; norm_num) (by rw [sq_walk_area, sq_Q]; norm_num)
    (by rw [sq_wind_int, sq_Q])).1
  rw [sq_walk_area, sq_Q] at this
  exact this

/-- Non-vacuity of the uniform conditional assembly on the square walk with `f = 0`. -/
example : ∃ C : ℝ, 0 < C ∧ ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
    wulffPolyShoelace w (wulffPolyEdgesY Z) * 8 ≤ (8 + sqT.length * (8 - 8) / 2) ^ 2 := by
  obtain ⟨C, hC, h⟩ := wulff_walk_hull_stable_of_area_floor_uniform (sqT.map Prod.fst) sq_angles 2 8
    (by norm_num)
  obtain ⟨w, Z, -, -, hQ, -⟩ := h sqT rfl sq_box (by rw [sq_Q]) (0, 0) (0, 0) sqWalk 0 sq_nonneg
    sq_dirs sq_lengths sq_closed (by rw [sq_walk_area]; norm_num) (by rw [sq_walk_area]; norm_num)
    (by rw [sq_walk_area, sq_hull_vol]; norm_num)
  rw [sq_walk_area, sq_Q] at hQ
  exact ⟨C, hC, w, Z, hQ⟩

end Coelestis.Surface.WulffWindingNumberTest
