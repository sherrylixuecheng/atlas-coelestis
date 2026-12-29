import Coelestis.Surface.WulffTensionShape

/-!
# Tests for SF-09 · Wulff shape for prescribed facet tensions

Four facets at angles `0, π/2, π, 3π/2` with tensions `1`: the Wulff set is the square `[-1, 1]²`.
Known answers: `(0, 0)` lies in the Wulff set and `(2, 0)` does not; the square (lengths `2`,
start vertex `(-1, -1)`) has support numbers `[1, 1, 1, 1]`, so every facet is active; its
crystalline energy is `8`, the `4 × 1` rectangle of the same area has energy `10`. The general
theorems give existence of the Wulff polygon and the comparison `8 ≤ 10`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface.WulffTensionShapeTest

open Coelestis.Surface

noncomputable def sqG : List (ℝ × ℝ) := [(0, 1), (π / 2, 1), (π, 1), (π / 2 + π, 1)]

noncomputable def sqK : List (ℝ × ℝ × ℝ) :=
  [(0, 1, 2), (π / 2, 1, 2), (π, 1, 2), (π / 2 + π, 1, 2)]

def rectX : List ℝ := [4, 1, 4, 1]

theorem sqG_angles : WulffPolyAngles (sqG.map Prod.fst) := by
  simp only [sqG, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

theorem sqK_angles : WulffPolyAngles (sqK.map Prod.fst) := by
  simp only [sqK, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩, ?_, ?_⟩ <;> linarith [pi_pos]

example : ((0 : ℝ), (0 : ℝ)) ∈ wulffTensionSet sqG := by
  simp only [wulffTensionSet, Set.mem_ofPred_eq]
  intro g hg
  simp only [sqG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> norm_num [wulffPolyCross]

example : ((2 : ℝ), (0 : ℝ)) ∉ wulffTensionSet sqG := by
  intro h
  have := h (π / 2, 1) (by simp [sqG])
  norm_num [wulffPolyCross, wulffPolyDir] at this

theorem sq_ysum : wulffPolyYSum sqK = 0 := by
  simp [sqK, wulffPolyYSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem pair_eq : wulffTensionPair sqK rectX =
    [(0, 4, 2), (π / 2, 1, 2), (π, 4, 2), (π / 2 + π, 1, 2)] := rfl

theorem pair_xsum : wulffPolyXSum (wulffTensionPair sqK rectX) = 0 := by
  rw [pair_eq]
  simp [wulffPolyXSum, wulffPolyDir, cos_add_pi, sin_add_pi, Prod.ext_iff]

theorem sq_area : wulffPolyShoelace (-1, -1) (wulffPolyEdgesY sqK) = 8 := by
  simp [sqK, wulffPolyShoelace, wulffPolyEdgesY, wulffPolyDir, wulffPolyCross, cos_add_pi,
    sin_add_pi]
  norm_num

theorem pair_area : wulffPolyShoelace (0, 0) (wulffPolyEdgesX (wulffTensionPair sqK rectX)) = 8 := by
  rw [pair_eq]
  simp [wulffPolyShoelace, wulffPolyEdgesX, wulffPolyDir, wulffPolyCross, cos_add_pi, sin_add_pi]
  norm_num

theorem sq_support : wulffPolySupport (-1, -1) sqK = [1, 1, 1, 1] := by
  simp [sqK, wulffPolySupport, wulffPolyDir, wulffPolyCross, cos_add_pi, sin_add_pi]
  norm_num

theorem sq_energy : wulffTensionEnergy sqK (sqK.map fun k => k.2.2) = 8 := by
  norm_num [wulffTensionEnergy, sqK]

theorem rect_energy : wulffTensionEnergy sqK rectX = 10 := by
  norm_num [wulffTensionEnergy, sqK, rectX]

/-- Existence of the Wulff polygon for the square tensions. -/
example : ∃ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)), K.map (fun k => (k.1, k.2.1)) = sqG ∧
    0 < wulffPolyShoelace w (wulffPolyEdgesY K) := by
  obtain ⟨-, -, -, w, K, h1, -, -, h4, -⟩ := wulff_tension_shape sqG sqG_angles (by simp [sqG])
  exact ⟨w, K, h1, h4⟩

/-- Minimality: the square's energy `8` is at most the rectangle's `10`. -/
example : wulffTensionEnergy sqK (sqK.map fun k => k.2.2) ≤ wulffTensionEnergy sqK rectX :=
  wulff_tension_minimizes (0, 0) (-1, -1) sqK rectX sqK_angles rfl sq_ysum pair_xsum
    (by rw [sq_area]; norm_num) (by rw [pair_area, sq_area]) (by norm_num [rectX])
    (by rw [sq_support]; norm_num [sqK])

end Coelestis.Surface.WulffTensionShapeTest
