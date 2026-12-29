import CoelestisStatements.Surface.WulffBodyEquality

/-!
# SF-09 · Exact Lebesgue area of a convex polygon and the equality case as an equivalence

**Theory.** Planar Wulff inequality with Lebesgue area (`Surface.WulffPolygonVolume`, SF-09.12) and
its equality case (`Surface.WulffBodyEquality`, `wulff_body_volume_energy_eq`). Round 8 proved only that an admissible
convex polygon has Lebesgue measure at most half its shoelace sum; this module proves equality and
uses it for the converse of `wulff_body_volume_energy_eq`.

**Results.**
* `wulff_polygon_volume_eq`: for an admissible convex closed polygon (facet angles as in
  `WulffPolyAngles`, edge lengths `yᵢ ≥ 0`, `∑ yᵢdᵢ = 0`, positive shoelace sum) the convex hull of
  its vertices has Lebesgue measure exactly half the shoelace sum.
* `wulff_polygon_volume_energy_eq_of_dilate`: if `W` is such a polygon and a closed walk `L` has
  its edges in the facet directions of `W`, total length `k yᵢ` in direction `φᵢ`, and shoelace sum
  `k² · 2A(W)` (the area of its convex rearrangement `k W`), then `(2A(L)) · (2|W|) = E_W(L)²`.
* `wulff_body_volume_energy_eq_iff`: for compact `W` with `0 ∈ interior W` and a closed walk with
  `ℓₖ ≥ 0` and positive area, equality in the Lebesgue-area Wulff inequality holds if and only if
  `W` is such a polygon, the per-direction lengths of `L` are `k > 0` times its edge lengths, and
  `2A(L) = k² · 2A(W)`.

**Assumptions.** As in SF-09.12. In the equivalence the condition `2A(L) = k² · 2A(W)`
cannot be dropped: a non-convex walk with the same per-direction lengths has a smaller area
(rearrangement inequality `wulff_walk_area_le`) and gives a strict inequality.

**Not covered.** That a walk satisfying the right-hand side traces `c + k W`, i.e. that the convex
hull of its vertices is a translate of `k W` (equality case of the rearrangement inequality `wulff_walk_area_le`,
not proved); curved competitors; dimension three.

**Proof sketch.** Lower bound `|P| ≥ Q(y)/2` (with `Q(y)` the shoelace sum) by induction on the
number of edges. Triangles and quadrilaterals: the fan triangles `(w, v₁, v₂)` and `(w, v₂, v₃)` lie
in `P` (every half-plane is convex), on opposite sides of the line `w v₂`, and a triangle has
measure at least half its cross product (image of the unit triangle, which contains a region
between two graphs of area `1/2`). Five or more edges: as in round 1, some interior corner `b` has
`φ_c − φ_a < π`; deleting edge `b` and extending its neighbours gives an admissible polygon `P'`
with `Q(P') = Q(P) + αβ sin(φ_c − φ_a) y_b²` (round 1's `mixed_cut`), and `P' ⊆ P ∪ Δ` for the
corner triangle `Δ` of area exactly that increment, so `|P| ≥ |P'| − |Δ| ≥ Q(P)/2`. Round 8 gives
the upper bound. The energy of `L` against `W` is `k Q(y)` (rounds 5, 6 and the mixed-form identity
of round 1); equality then reduces to `2A(L) · Q(y) = k² Q(y)²`.

Catalogue: SF-09 (numbering proposed after `wulff_body_volume_energy_eq`).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffBodyEqualityIff.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- **Lebesgue area of an admissible convex polygon.** The convex hull of the vertices of an
admissible convex closed polygon with `yᵢ ≥ 0` and positive shoelace sum has Lebesgue measure equal
to half the shoelace sum. -/
theorem wulff_polygon_volume_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T)) :
    MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) =
      ENNReal.ofReal (wulffPolyShoelace w (wulffPolyEdgesY T) / 2) := by
  sorry

/-- **Converse of the equality case.** If `W` is an admissible convex polygon (convex hull of its
vertices) and the closed walk `L` has its edges in the facet directions of `W`, per-direction lengths
`k yᵢ`, and the area of its convex rearrangement `k² A(W)`, then equality holds in the
Lebesgue-area Wulff inequality. -/
theorem wulff_polygon_volume_energy_eq_of_dilate (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (v : ℝ × ℝ) (L : List (ℝ × ℝ)) (k : ℝ)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2)
    (hSk : wulffPolyShoelace v (wulffWalkEdges L) =
      k ^ 2 * wulffPolyShoelace w (wulffPolyEdgesY T)) :
    wulffPolyShoelace v (wulffWalkEdges L) *
        (2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) =
      wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) L ^ 2 := by
  sorry

/-- **Equality case of the Wulff inequality with Lebesgue area, as an equivalence.** For compact
`W` with `0` in its interior and a closed walk `L` with nonnegative lengths and positive shoelace
sum, `(2A(L)) · (2|W|) = E_W(L)²` holds if and only if `W` is the convex hull of the vertices of an
admissible convex closed polygon whose facet directions contain those of `L`, the per-direction
lengths of `L` are `k > 0` times the edge lengths of `W`, and `2A(L) = k² · 2A(W)` (the walk has
the area of its convex rearrangement `k W`). -/
theorem wulff_body_volume_energy_eq_iff (W : Set (ℝ × ℝ)) (hWc : IsCompact W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L)) :
    wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) =
        wulffWalkSetEnergy W L ^ 2 ↔
      ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (k : ℝ), WulffPolyAngles (T.map Prod.fst) ∧
        (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧
        0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
        W = convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
        (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) ∧
        0 < k ∧ (∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2) ∧
        wulffPolyShoelace v (wulffWalkEdges L) =
          k ^ 2 * wulffPolyShoelace w (wulffPolyEdgesY T) := by
  sorry

end Coelestis.Surface
