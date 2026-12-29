import Coelestis.Surface.WulffPolygonEquality

/-!
# Tests for SF-09 · equality case and support numbers of the Wulff polygon

Directions `0, π/2, π, 3π/2`. Known answers:
* the square of side `4` (`x`) against the square of side `2` (`y`): `Q(x) = 32`, `Q(y) = 8`,
  `B(x, y) = 16`, so `Q(x) Q(y) = B²`, and the equality theorem returns a ratio, which must be `2`;
* the `4 × 1` rectangle against the Wulff square `[-1, 1]²`: same area, energies `10` and `8`; the
  uniqueness theorem shows independently that the energies differ;
* tensions `1` on the four facets: the vertex `(-1, -1)` of the Wulff square lies in the Wulff set
  and attains the support number `1` of the first facet; the support theorem applies.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffPolygonEqualityTest

open Coelestis.Surface

/-- Square of side `4` (`x`) and square of side `2` (`y`). -/
noncomputable def sqT : List (ℝ × ℝ × ℝ) :=
  [(0, 4, 2), (π / 2, 4, 2), (π, 4, 2), (π / 2 + π, 4, 2)]

/-- `4 × 1` rectangle (`x`) and the Wulff square of side `2` (`y`). -/
noncomputable def rectT : List (ℝ × ℝ × ℝ) :=
  [(0, 4, 2), (π / 2, 1, 2), (π, 4, 2), (π / 2 + π, 1, 2)]

noncomputable def sqG : List (ℝ × ℝ) := [(0, 1), (π / 2, 1), (π, 1), (π / 2 + π, 1)]

theorem sq_angles : WulffPolyAngles (sqT.map Prod.fst) := by
  simp only [sqT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem rect_angles : WulffPolyAngles (rectT.map Prod.fst) := by
  simp only [rectT, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem sqG_angles : WulffPolyAngles (sqG.map Prod.fst) := by
  simp only [sqG, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem sq_xsum : wulffPolyXSum sqT = 0 := by
  simp [sqT, wulffPolyXSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem sq_ysum : wulffPolyYSum sqT = 0 := by
  simp [sqT, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem rect_xsum : wulffPolyXSum rectT = 0 := by
  simp [rectT, wulffPolyXSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem rect_ysum : wulffPolyYSum rectT = 0 := by
  simp [rectT, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem sq_QX : wulffPolyMixed (wulffPolyDiagX sqT) = 32 := by
  simp [sqT, wulffPolyMixed, wulffPolyDiagX, wulffPolyYSum, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

theorem sq_QY : wulffPolyMixed (wulffPolyDiagY sqT) = 8 := by
  simp [sqT, wulffPolyMixed, wulffPolyDiagY, wulffPolyYSum, wulffPolyDir, wulffPolyCross,
    cos_add_pi, sin_add_pi]
  norm_num

theorem sq_B : wulffPolyMixed sqT = 16 := by
  simp [sqT, wulffPolyMixed, wulffPolyYSum, wulffPolyDir, wulffPolyCross, cos_add_pi, sin_add_pi]
  norm_num

/-- Equality case: the two squares are proportional, with ratio `2`. -/
example : ∃ lam : ℝ, lam = 2 ∧ ∀ t ∈ sqT, t.2.1 = lam * t.2.2 := by
  obtain ⟨lam, h⟩ := wulff_polygon_minkowski_eq sqT sq_angles sq_xsum sq_ysum
    (by rw [sq_QY]; norm_num) (by rw [sq_QX, sq_QY, sq_B]; norm_num)
  have h0 := h (0, 4, 2) (by simp [sqT])
  refine ⟨lam, ?_, h⟩
  dsimp only at h0
  linarith

theorem rect_area : wulffPolyShoelace (0, 0) (wulffPolyEdgesX rectT) = 8 := by
  simp [rectT, wulffPolyShoelace, wulffPolyEdgesX, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

theorem square_area : wulffPolyShoelace (-1, -1) (wulffPolyEdgesY rectT) = 8 := by
  simp [rectT, wulffPolyShoelace, wulffPolyEdgesY, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

/-- The rectangle has the Wulff square's area but is not a translate of it, so by uniqueness its
energy differs from the square's (it is `10` against `8`). -/
example : wulffPolyEnergy (-1, -1) rectT ≠ wulffPolyEnergy (-1, -1) (wulffPolyDiagY rectT) := by
  intro hE
  have h := wulff_polygon_minimizer_unique (0, 0) (-1, -1) (-1, -1) rectT rect_angles rect_xsum
    rect_ysum (by rw [square_area]; norm_num) (by rw [rect_area, square_area]) hE
    (π / 2, 1, 2) (by simp [rectT])
  norm_num at h

/-- The vertex `(-1, -1)` of the Wulff square lies in the Wulff set and attains the first support
number `1`. -/
example : ((-1 : ℝ), (-1 : ℝ)) ∈ wulffTensionSet sqG ∧
    wulffPolyCross ((-1 : ℝ), (-1 : ℝ)) (wulffPolyDir 0) = 1 := by
  refine ⟨?_, by norm_num [wulffPolyCross, wulffPolyDir]⟩
  intro g hg
  simp only [sqG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    norm_num [wulffPolyCross, wulffPolyDir, cos_add_pi, sin_add_pi]

/-- The support theorem applies to the square tensions: some vertex walk has all vertices in `W`. -/
example : ∃ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)), K.map (fun k => (k.1, k.2.1)) = sqG ∧
    w ∈ wulffTensionSet sqG := by
  obtain ⟨w, K, h1, -, -, -, -, hv, -⟩ :=
    wulff_tension_support_attained sqG sqG_angles (by simp [sqG])
  refine ⟨w, K, h1, ?_⟩
  simpa [ysum_nil] using hv [] K rfl

end Coelestis.Surface.WulffPolygonEqualityTest
