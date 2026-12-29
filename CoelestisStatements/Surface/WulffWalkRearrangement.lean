import CoelestisStatements.Surface.WulffPolygonEquality

/-!
# SF-09 · Wulff inequality and minimality for non-convex polygonal competitors

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffPolygonMinkowski`: admissible
edge directions `dᵢ = (cos φᵢ, sin φᵢ)` (angles increasing, consecutive gaps including the
wrap-around gap in `(0, π)`), outward normals `nᵢ = (sin φᵢ, −cos φᵢ)`, Wulff polygon `W` with edge
lengths `yᵢ` and support numbers `γᵢ`. The competitor is now any **closed polygonal walk**: a list of
edges `(ψₖ, ℓₖ)`, `ℓₖ ≥ 0`, traversed in the given order, each edge pointing in one of the facet
directions (`(cos ψₖ, sin ψₖ) = dᵢ` for some `i`). Edges may come in any order, the same direction
may occur several times, and the walk may be non-convex or self-intersecting; its area is the signed
shoelace area. Every simple counterclockwise polygon (convex or not) with edges in the facet
directions is such a walk, with shoelace sum equal to twice its area. The crystalline energy of the
walk is `∑ᵢ γᵢ · (total length of its edges in direction dᵢ)`.

**Results.**
* `wulff_walk_area_le`: the convex polygon obtained by sorting the walk's edges by angle (edge
  length `xᵢ` = total length of the walk in direction `dᵢ`) closes, and its area is at least the
  walk's signed area.
* `wulff_walk_energy_sq`: the Wulff inequality `E² ≥ 4 A(walk) A(W)` for walks.
* `wulff_walk_minimizes`: among walks with the area of `W`, the energy of `W` is minimal.

**Polygon class and what is not covered.** The comparison is with the *convex rearrangement* (same
edge vectors, sorted by angle), not with the convex hull: it has the same crystalline energy as the
walk, so only the area comparison is needed. A polygon with an edge direction outside the facet set
is covered after inserting that direction into the list with `W`-length `0` (its support number is
then `h_W(n)`), provided the enlarged angle list is still admissible. Not covered: the statement that
the convex hull of a simple polygon has no larger crystalline energy (its edges need not lie in the
facet directions), curved boundaries, dimension three.

**Proof sketch.** Write `S(L) = ∑_{j<k} eⱼ × eₖ` for the edge vectors; for a closed walk this is the
shoelace sum and is invariant under cyclic rotation. (1) *Merging*: two edges `a₁, a₂` in the same
direction `d` with a block `X` between them can be made adjacent, either by moving `a₁` forward past
`X` (change `2|a₁| (s_X × d)`) or `a₂` backward (change `2|a₂| (d × s_X)`); one change is `≥ 0`, and
adjacent parallel edges merge without changing `S`. Hence all edges in one direction can be merged
into one without decreasing `S`. (2) *Corner cutting*, as in `wulff_polygon_minkowski`: replacing
the single edge `ℓ dₖ` by `αℓ dₖ₋₁, βℓ dₖ₊₁` adds `αβ sin(φₖ₊₁ − φₖ₋₁) ℓ²` to `S`, exactly the
amount added to the area form `Q` of the sorted polygon; this reduces five or more directions to
four. (3) *Half-plane base*: if three directions satisfy `dᵢ × dⱼ ≥ 0` in the listed order, then
for any open walk on them `S` is at most its value for the sorted order (induction on the walk).
With three or four admissible directions, merging one direction and rotating it to the front leaves
such a three-direction walk (for a triangle with a dummy direction of length `0`; for four
directions either `φ₁, φ₂, φ₃` or `φ₃, φ₀ + 2π, φ₁ + 2π`), and closure identifies the bound with `Q`.

Catalogue: SF-09 (proposed SF-09.8–SF-09.9).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffWalkRearrangement.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- Edge vector `ℓ (cos ψ, sin ψ)` of a walk entry `(ψ, ℓ)`. -/
noncomputable def wulffWalkVec (e : ℝ × ℝ) : ℝ × ℝ := e.2 • wulffPolyDir e.1

/-- Edge vectors of a polygonal walk, given as entries `(ψ, ℓ)` in traversal order. -/
noncomputable def wulffWalkEdges (L : List (ℝ × ℝ)) : List (ℝ × ℝ) := L.map wulffWalkVec

/-- Sum of the edge vectors; the walk is closed when it vanishes. -/
noncomputable def wulffWalkSum (L : List (ℝ × ℝ)) : ℝ × ℝ := (wulffWalkEdges L).sum

/-- Total length of the edges of `L` pointing in the direction `(cos φ, sin φ)`. -/
noncomputable def wulffWalkLength (L : List (ℝ × ℝ)) (φ : ℝ) : ℝ :=
  (L.map fun e => if wulffPolyDir e.1 = wulffPolyDir φ then e.2 else 0).sum

/-- Crystalline energy of the walk `L`: `∑ᵢ γᵢ · (total length of the edges of L in direction dᵢ)`,
with the support numbers `γᵢ` of the Wulff polygon with first vertex `w` and edge list `T`. -/
noncomputable def wulffWalkEnergy (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ)) : ℝ :=
  (List.zipWith (· * ·) (wulffPolySupport w T) (T.map fun t => wulffWalkLength L t.1)).sum

/-- **Rearrangement inequality for closed walks.** A closed polygonal walk with nonnegative edge
lengths and edges in the admissible facet directions of `T`, whose total length in each direction
`dᵢ` is `xᵢ`, has signed area at most that of the convex polygon with edge lengths `xᵢ` (its edges
sorted by angle); that polygon closes. -/
theorem wulff_walk_area_le (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) :
    wulffPolyXSum T = 0 ∧
      wulffPolyShoelace v (wulffWalkEdges L) ≤ wulffPolyShoelace v' (wulffPolyEdgesX T) := by
  sorry

/-- **Wulff inequality for closed walks.** `(2A(walk)) (2A(W)) ≤ E(walk)²`, where `E(walk)` is the
crystalline energy of the walk computed with the support numbers of `W`. -/
theorem wulff_walk_energy_sq (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T)) :
    wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
      wulffWalkEnergy w T L ^ 2 := by
  sorry

/-- **Wulff minimality among closed walks of equal area.** A closed walk (convex or not, any edge
order) with edges in the facet directions and the area of `W` has crystalline energy at least that
of `W`, provided the support numbers of `W` are nonnegative. -/
theorem wulff_walk_minimizes (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hArea : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hγ : ∀ g ∈ wulffPolySupport w T, 0 ≤ g) :
    wulffPolyEnergy w (wulffPolyDiagY T) ≤ wulffWalkEnergy w T L := by
  sorry

end Coelestis.Surface
