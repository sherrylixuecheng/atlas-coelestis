import CoelestisStatements.Surface.WulffBodyEqualityIff

/-!
# SF-09 · Equality in the rearrangement inequality: convex position and the hull form

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffWalkRearrangement`: admissible
facet directions `dᵢ = (cos φᵢ, sin φᵢ)` listed in `T`, and a closed polygonal walk `L = [(ψₖ, ℓₖ)]`
with `ℓₖ ≥ 0` whose edges point in facet directions, with total length `xᵢ` in direction `dᵢ`.
The rearrangement inequality (`wulff_walk_area_le`) says that the shoelace sum `S(L)` (twice the signed area)
is at most the shoelace sum `Q(x)` of the convex polygon with edge lengths `xᵢ`. This module
studies walks attaining equality `S(L) = Q(x)`, and the equality case of the Wulff inequality.

**Results.**
* `wulffWalkVerts v L`: the vertex list `v, v + e₀, v + e₀ + e₁, …` of the walk started at `v`
  (it ends with `v + ∑ eₖ`, which is `v` again for a closed walk).
* `wulff_walk_eq_convex_position`: if `S(L) = Q(x)`, every three vertices taken in walk order turn
  weakly to the left: for every sublist `[p, q, r]` of the vertex list, `(q − p) × (r − q) ≥ 0`
  (the vertex sequence is in weakly convex position, traversed counterclockwise).
* `wulff_walk_eq_support_line` (helper): if `S(L) = Q(x)`, every edge of positive length lies on a
  supporting line of the vertex set.
* `wulff_walk_eq_hull_energy`: if `S(L) = Q(x)`, the anisotropic energy of `L` measured with the
  support function of its own vertex hull `K` equals `S(L)`: `∑ₖ ℓₖ h_K(nₖ) = S(L)`.
* `wulff_walk_eq_hull_polygon`: if `S(L) = Q(x) > 0`, `K` is the vertex hull of an admissible convex
  closed polygon `T'` of positive area whose edge length in each of its facet directions is the
  total length of `L` in that direction.
* `wulff_body_volume_energy_eq_hull`: the equality case of the Lebesgue-area Wulff inequality
  (`wulff_body_volume_energy_eq`/SF-09.13) with the hull of `L` described: `W` is a polygon `T`, the per-direction
  lengths of `L` are `k yᵢ`, and the vertex hull of `L` is the polygon `T'` with those lengths.

**Assumptions.** As in `wulff_walk_area_le`: `T` admissible, `ℓₖ ≥ 0`, edges in facet directions, per-direction
lengths `xᵢ`, `L` closed; plus `S(L) = Q(x)`; positivity `S(L) > 0` only for the hull statements.
Positivity is needed there: a walk going back and forth along one line has `S = Q = 0`, but its
hull can be shorter than the segment of length `xᵢ`.

**Not covered.** The polygon `T'` is produced by the circumscription of `wulff_body_circumscribed` and is not
identified with the list `T` itself: that two admissible convex polygons with the same edge length
in every direction have translated vertex hulls (zero-length edges, the choice of angle
representatives and the cyclic starting point being irrelevant) is not proved here. With it, the
hull form reads `convexHull(vertices of L) = c + convexHull(vertices of the x-polygon of T)`, and
in the Wulff setting `convexHull(vertices of L) = c + k • W`.

**Proof sketch.** (1) For a split `L = A ++ B ++ C ++ D`, the walk `A ++ C ++ B ++ D` has the same
edges, so `wulff_walk_area_le` bounds its shoelace sum by `Q(x) = S(L)`; the exchange changes the shoelace sum by
exactly `−2 (∑B) × (∑C)`, hence `(∑B) × (∑C) ≥ 0`. A sublist `[p, q, r]` of the vertex list is such
a split with `q − p = ∑B`, `r − q = ∑C`. (2) Taking `B` or `C` to be one edge gives the supporting
lines, and a linear functional is maximised over a convex hull at a generating point, so
`h_K(nₖ) = ⟨vₖ, nₖ⟩` and `S(L) = ∑ₖ ⟨vₖ, ℓₖ nₖ⟩ = ∑ₖ ℓₖ h_K(nₖ)`. (3) Seen from the first vertex the
later vertices turn weakly left, so the fan triangles `(v₀, vⱼ, vⱼ₊₁)` lie on alternate sides of the
rays `v₀vⱼ` (null lines) and `|K| ≥ ∑ⱼ (vⱼ − v₀) × (vⱼ₊₁ − v₀)/2 = S(L)/2 > 0`; so `K` has an interior
point `c`. For `W = K − c`, SF-09.12 with `E_W(L) = S(L)` gives `S(L) · 2|W| ≤ S(L)²`, i.e.
`2|W| ≤ S(L)`; hence `2|W| = S(L)`, equality holds in SF-09.12, and SF-09.13 and `wulff_polygon_volume_eq` give
`W = convexHull(vertices of T')`, `S(L) = k² Q(y') = Q(y')`, so `k = 1`. (4) In the Wulff setting the
per-direction lengths `k yᵢ` of SF-09.13 and `S(L) = k² Q(y) = Q(k y)` put `L` in the situation of (3).

Catalogue: SF-09 (numbering proposed after SF-09.13).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffWalkConvexPosition.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- Vertices `v, v + e₀, v + e₀ + e₁, …, v + ∑ eₖ` of the walk `L` started at `v`. -/
noncomputable def wulffWalkVerts : ℝ × ℝ → List (ℝ × ℝ) → List (ℝ × ℝ)
  | v, [] => [v]
  | v, e :: L => v :: wulffWalkVerts (v + wulffWalkVec e) L

/-- **Equality in the rearrangement inequality forces convex position.** If a closed walk with
nonnegative lengths and edges in the admissible facet directions of `T` has the shoelace sum of its
convex rearrangement (equality in `wulff_walk_area_le`), then every three of its vertices, taken in walk order,
turn weakly to the left: `(q − p) × (r − q) ≥ 0` for every sublist `[p, q, r]` of the vertex list. -/
theorem wulff_walk_eq_convex_position (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T)) :
    ∀ p q r : ℝ × ℝ, [p, q, r].Sublist (wulffWalkVerts v L) →
      0 ≤ wulffPolyCross (q - p) (r - q) := by
  sorry

/-- **Supporting lines of an equality walk.** Under the hypotheses of
`wulff_walk_eq_convex_position`, an edge `e` of positive length starting at the vertex
`v + ∑ A` lies on a supporting line of the vertex set: every vertex `u` has
`⟨u, n⟩ ≤ ⟨v + ∑ A, n⟩` for the outward normal `n` of `e` (`⟨p, n⟩ = p × d`). -/
theorem wulff_walk_eq_support_line (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T))
    (A : List (ℝ × ℝ)) (e : ℝ × ℝ) (C : List (ℝ × ℝ)) (hsplit : L = A ++ e :: C)
    (he : 0 < e.2) :
    ∀ u ∈ wulffWalkVerts v L,
      wulffPolyCross u (wulffPolyDir e.1) ≤
        wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1) := by
  sorry

/-- **An equality walk measured with its own vertex hull.** Under the hypotheses of
`wulff_walk_eq_convex_position`, the anisotropic energy `∑ₖ ℓₖ h_K(nₖ)` of `L` with respect to its
vertex hull `K = convexHull(vertices of L)` equals the shoelace sum `S(L)` (twice its area). -/
theorem wulff_walk_eq_hull_energy (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T)) :
    wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L =
      wulffPolyShoelace v (wulffWalkEdges L) := by
  sorry

/-- **The vertex hull of an equality walk is the convex polygon of its edge lengths.** Under the
hypotheses of `wulff_walk_eq_convex_position` and with positive shoelace sum, the convex hull of
the vertices of `L` is the vertex hull of an admissible convex closed polygon of positive area whose
facet directions contain every edge direction of `L` and whose edge length in each facet direction
is the total length of `L` in that direction. -/
theorem wulff_walk_eq_hull_polygon (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T))
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L)) :
    ∃ (w : ℝ × ℝ) (T' : List (ℝ × ℝ × ℝ)), WulffPolyAngles (T'.map Prod.fst) ∧
      (∀ t ∈ T', 0 ≤ t.2.2) ∧ wulffPolyYSum T' = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY T') ∧
      (∀ e ∈ L, ∃ t ∈ T', wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      (∀ t ∈ T', wulffWalkLength L t.1 = t.2.2) ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts v L} = convexHull ℝ {u | u ∈ wulffPolyVerts w T'} := by
  sorry

/-- **Equality case of the Lebesgue-area Wulff inequality, hull form.** For compact `W` with `0`
in its interior and a closed walk `L` with nonnegative lengths and positive shoelace sum, equality
`(2A(L)) · (2|W|) = E_W(L)²` implies: `W` is the vertex hull of an admissible convex closed polygon
`T` (edge lengths `yᵢ`) whose facet directions contain those of `L`, the per-direction lengths of
`L` are `k yᵢ` with `k > 0`, and the vertex hull of `L` is the vertex hull of an admissible convex
closed polygon `T'` whose edge length in each of its facet directions is the total length of `L` in
that direction (so `k` times the corresponding edge length of `W`, `0` in directions not used). -/
theorem wulff_body_volume_energy_eq_hull (W : Set (ℝ × ℝ)) (hWc : IsCompact W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L))
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) =
      wulffWalkSetEnergy W L ^ 2) :
    ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (k : ℝ) (w' : ℝ × ℝ) (T' : List (ℝ × ℝ × ℝ)),
      WulffPolyAngles (T.map Prod.fst) ∧ (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
      W = convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      0 < k ∧ (∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2) ∧
      WulffPolyAngles (T'.map Prod.fst) ∧ (∀ t ∈ T', 0 ≤ t.2.2) ∧ wulffPolyYSum T' = 0 ∧
      0 < wulffPolyShoelace w' (wulffPolyEdgesY T') ∧
      (∀ e ∈ L, ∃ t ∈ T', wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      (∀ t ∈ T', wulffWalkLength L t.1 = t.2.2) ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts v L} = convexHull ℝ {u | u ∈ wulffPolyVerts w' T'} := by
  sorry

end Coelestis.Surface
