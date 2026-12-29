import CoelestisTest.Surface.WulffPolygonVolume
import Coelestis.Surface.WulffBodyEqualityIff

/-!
# Tests for SF-09 · Exact polygon area and the equality case as an equivalence

Known answers, with the `2 × 2` square polygon `polyT` (first vertex `(-1, -1)`, facet angles
`0, π/2, π, 3π/2`, lengths `2`) from the round-8 tests:
* its vertex hull has Lebesgue measure exactly `4` (round 8 gave only `≤ 4`);
* the `4 × 4` square walk (`k = 2`, shoelace `32 = 2² · 8`) satisfies every hypothesis of the
  converse, which then gives `E² = 32 · (2 · 4) = 256`, i.e. energy `16 = 2 · 8`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffBodyEqualityIffTest

open Coelestis.Surface Coelestis.Surface.WulffPolygonVolumeTest

theorem square_volume :
    MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}) =
      ENNReal.ofReal 4 := by
  rw [wulff_polygon_volume_eq (-1, -1) polyT polyT_angles polyT_nonneg polyT_ysum
    (by rw [polyT_area]; norm_num), polyT_area]
  norm_num

/-- The `4 × 4` square as a walk. -/
noncomputable def bigL : List (ℝ × ℝ) := [(0, 4), (π / 2, 4), (π, 4), (π / 2 + π, 4)]

theorem big_area : wulffPolyShoelace (-1, -1) (wulffWalkEdges bigL) = 32 := by
  simp [bigL, wulffWalkEdges, wulffWalkVec, wulffPolyShoelace, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

theorem big_dirs : ∀ e ∈ bigL, ∃ t ∈ polyT, wulffPolyDir e.1 = wulffPolyDir t.1 := by
  intro e he
  simp only [bigL, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨(0, 2, 2), by simp [polyT], rfl⟩
  · exact ⟨(π / 2, 2, 2), by simp [polyT], rfl⟩
  · exact ⟨(π, 2, 2), by simp [polyT], rfl⟩
  · exact ⟨(π / 2 + π, 2, 2), by simp [polyT], rfl⟩

theorem big_lengths : ∀ t ∈ polyT, wulffWalkLength bigL t.1 = 2 * t.2.2 := by
  intro t ht
  simp only [polyT, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    norm_num [bigL, wulffWalkLength, wulffPolyDir, cos_add_pi, sin_add_pi]

/-- The converse applied to the doubled square: equality, with energy squared `256`. -/
example : wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts (-1, -1) polyT}) bigL ^ 2 =
    256 := by
  have h := wulff_polygon_volume_energy_eq_of_dilate (-1, -1) polyT polyT_angles polyT_nonneg
    polyT_ysum (by rw [polyT_area]; norm_num) (-1, -1) bigL 2 big_dirs big_lengths
    (by rw [big_area, polyT_area]; norm_num)
  rw [← h, big_area, square_volume, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end Coelestis.Surface.WulffBodyEqualityIffTest
