import CoelestisStatements.Surface.WulffPolygonVolume

/-!
# SF-09 · Equality case of the Lebesgue-area Wulff inequality for a general Wulff shape

**Theory.** Planar Wulff inequality with a general Wulff shape `W` and polygonal competitors, as in
`Surface.WulffPolygonVolume` (SF-09.12): for bounded `W` with `0 ∈ interior W` and a closed walk
`L = [(ψₖ, ℓₖ)]`, `ℓₖ ≥ 0`, `(2A(L)) · (2|W|) ≤ E_W(L)²`, where `2A(L)` is the shoelace sum,
`|W|` the Lebesgue measure and `E_W(L) = ∑ ℓₖ h_W(n(ψₖ))` with `h_W` the support function of `W`.
This module proves the equality case.

**Result.** `wulff_body_volume_energy_eq`: if `W` is compact with `0 ∈ interior W`, `A(L) > 0` and
equality holds, then `W` is a convex polygon: `W` is the convex hull of the vertices of an
admissible convex closed polygon (directions `φᵢ`, edge lengths `yᵢ ≥ 0`) whose facet directions
contain every edge direction of `L`; `|W|` is half its shoelace sum; and the total length of `L` in
each direction `φᵢ` is `k · yᵢ` for one `k > 0`. So the convex rearrangement of `L` (its edges sorted
by angle) is a translate of `k · W`.

**Assumptions.** `W` compact (closedness is what is used; convexity is not assumed, it follows),
`0 ∈ interior W`; `L` closed with `ℓₖ ≥ 0` and positive shoelace sum.

**Not covered.** That the convex hull of `L` itself is `c + k · W` (for a non-convex walk this needs
the equality case of the rearrangement inequality `wulff_walk_area_le`, not proved); curved competitors; the
converse direction; dimension three.

**Proof sketch.** Circumscribe the polygon `W'` of `wulff_body_circumscribed`, with facet directions containing those
of `L` and `h_{W'} = h_W` there, so `E_W(L) = B(x, y)`, the mixed form of the per-direction lengths
`x` of `L` and the edge lengths `y` of `W'`. Then
`E² = S · 2|W| ≤ S · 2|W'| ≤ S · Q(y) ≤ Q(x) Q(y) ≤ B² = E²` (`wulff_polygon_volume_le`, rearrangement `wulff_walk_area_le`,
Minkowski SF-09.1). Equality throughout gives `|W| = |W'|` and `Q(x)Q(y) = B²`, so `x = k y` by
SF-09.6, with `k > 0` because `Q(x) ≥ S > 0`. Finally `W ⊆ W'`, `W' \ W` is null, `W'` is convex
with nonempty interior and `W` is closed, so `W' ⊆ W`.

The admissible-angle construction and the support-function bounds are copies (prefix `we9_`) of
the private helpers `wb_*` of `Surface.WulffConvexBody`; the null-difference lemma is a copy of
`subset_of_null_sdiff` from the SF-13 round-4 draft `Surface.WulffBoxConvexEquality`.

Catalogue: SF-09 (numbering proposed after SF-09.12).

Statement file: proof is `sorry`; see `Coelestis/Surface/WulffBodyEquality.lean`.
-/

set_option autoImplicit false

open Real MeasureTheory

namespace Coelestis.Surface

/-- **Equality case of the Wulff inequality with Lebesgue area.** Let `W` be compact with `0` in
its interior and `L` a closed polygonal walk with nonnegative lengths and positive shoelace sum.
If `(2A(L)) · (2|W|) = E_W(L)²`, then `W` is the convex hull of the vertices of an admissible convex
closed polygon whose facet directions contain every edge direction of `L`, `|W|` is half its
shoelace sum, and the total length of `L` in each facet direction is `k` times the corresponding
edge length of `W`, for one `k > 0`. -/
theorem wulff_body_volume_energy_eq (W : Set (ℝ × ℝ)) (hWc : IsCompact W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L))
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) =
      wulffWalkSetEnergy W L ^ 2) :
    ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (k : ℝ), WulffPolyAngles (T.map Prod.fst) ∧
      (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧ 0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
      W = convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
      (volume W).toReal = wulffPolyShoelace w (wulffPolyEdgesY T) / 2 ∧
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      0 < k ∧ ∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2 := by
  sorry

end Coelestis.Surface
