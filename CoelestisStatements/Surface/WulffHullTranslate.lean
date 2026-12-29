import CoelestisStatements.Surface.WulffWalkConvexPosition

/-!
# SF-09 · Polygons with equal per-direction edge lengths, and the literal hull form of the equality case

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffPolygonMinkowski`: a polygon is a
list `T` of entries `(φᵢ, xᵢ, yᵢ)` with admissible angles (`WulffPolyAngles`: strictly increasing,
consecutive gaps in `(0, π)`, total span in `(π, 2π)`) and its vertex list `wulffPolyVerts w T` is
`w, w + y₀d₀, w + y₀d₀ + y₁d₁, …` with `dᵢ = (cos φᵢ, sin φᵢ)`.

**Results.**
* `wulff_poly_hull_translate` (identification lemma): let `T₁`, `T₂` be admissible, `T₁` closed
  (`∑ y d = 0`), and suppose that for every direction `ψ` the total `y`-length of the entries of `T₁`
  with direction `d(ψ)` equals that of `T₂`. Then the vertex hulls are translates:
  `convexHull(vertices of T₁ from w₁) = c + convexHull(vertices of T₂ from w₂)` for some `c`.
  (The vertex *sets* are translates, `wulff_poly_verts_translate`.) The lists may differ by
  zero-length entries, by the choice of angle representatives modulo `2π` and by the cyclic starting
  point; no sign condition on the lengths and no closure of `T₂` is needed (closure of `T₂` follows).
* `wulff_walk_eq_hull_translate` (`wulff_walk_eq_hull_polygon`, literal form): a closed walk `L` with `ℓₖ ≥ 0`, edges in
  the admissible facet directions of `T`, per-direction lengths `xᵢ` and `S(L) = Q(x) > 0` has
  `convexHull(vertices of L) = c + convexHull(vertices of the x-polygon of T)`.
* `wulff_body_volume_energy_eq_translate` (`wulff_body_volume_energy_eq_hull`, literal form): in the equality case of the
  Lebesgue-area Wulff inequality for a compact Wulff shape `W` with `0 ∈ interior W` and a closed walk
  `L` of positive area, `W` is an admissible polygon, the per-direction lengths of `L` are `k yᵢ`
  (`k > 0`), and `convexHull(vertices of L) = c + k • W`.

**Assumptions.** As in `wulff_walk_eq_hull_polygon`/`wulff_body_volume_energy_eq_hull` (`Surface.WulffWalkConvexPosition`). The identification
lemma itself needs only admissible angle lists, closure of `T₁` and equal per-direction lengths.

**Not covered.** Curved competitors (non-polygonal `L`); dimension three.

**Proof sketch.** Admissible angles are strictly increasing with all differences `< 2π`, so the
directions in each list are pairwise distinct; hence equal per-direction totals mean that the entries
of nonzero length correspond one-to-one, with equal direction and length. Dropping zero-length
entries only removes duplicate vertices. Reduce angles to `r(φ) ∈ [0, 2π)`; an increasing list with
span `< 2π` splits as `A ++ B` with `B ++ A` strictly increasing in `r`. Two strictly `r`-sorted lists
of pairs `(r, y)` that are permutations of each other are equal, so the rotated lists have the same
edge vectors. Rotating a closed polygon to start at `w + ∑A` keeps its vertex set, and changing the
start point translates it. `wulff_walk_eq_hull_polygon`/`wulff_body_volume_energy_eq_hull` then combine the identification lemma with the polygon `T'`
of round 11 (`wulff_walk_eq_hull_polygon`, `wulff_body_volume_energy_eq_hull`): both `T'` and the
target polygon have, in every direction, the walk's total length (resp. `k` times the edge length of
`W`), and `convexHull (k • S) = k • convexHull S`.

Catalogue: SF-09 (numbering proposed after `wulff_body_volume_energy_eq_hull`).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffHullTranslate.lean`.
-/

set_option autoImplicit false

open Real
open scoped Pointwise

namespace Coelestis.Surface

/-- **Vertex sets of polygons with equal per-direction lengths are translates.** -/
theorem wulff_poly_verts_translate (w₁ w₂ : ℝ × ℝ) (T₁ T₂ : List (ℝ × ℝ × ℝ))
    (hA₁ : WulffPolyAngles (T₁.map Prod.fst)) (hA₂ : WulffPolyAngles (T₂.map Prod.fst))
    (hY₁ : wulffPolyYSum T₁ = 0)
    (hlen : ∀ ψ : ℝ, (T₁.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum =
      (T₂.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum) :
    ∃ c : ℝ × ℝ, {u | u ∈ wulffPolyVerts w₁ T₁} = c +ᵥ {u | u ∈ wulffPolyVerts w₂ T₂} := by
  sorry

/-- **Identification lemma.** Two admissible polygons, the first closed, with the same total edge
length in every direction have translated vertex hulls. -/
theorem wulff_poly_hull_translate (w₁ w₂ : ℝ × ℝ) (T₁ T₂ : List (ℝ × ℝ × ℝ))
    (hA₁ : WulffPolyAngles (T₁.map Prod.fst)) (hA₂ : WulffPolyAngles (T₂.map Prod.fst))
    (hY₁ : wulffPolyYSum T₁ = 0)
    (hlen : ∀ ψ : ℝ, (T₁.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum =
      (T₂.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum) :
    ∃ c : ℝ × ℝ, convexHull ℝ {u | u ∈ wulffPolyVerts w₁ T₁} =
      c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts w₂ T₂} := by
  sorry

/-- **Hull of an equality walk, literal form.** Under the hypotheses of `wulff_walk_eq_hull_polygon`,
the vertex hull of `L` is a translate of the vertex hull of the `x`-polygon of `T`. -/
theorem wulff_walk_eq_hull_translate (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T))
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L)) :
    ∃ c : ℝ × ℝ, convexHull ℝ {u | u ∈ wulffWalkVerts v L} =
      c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)} := by
  sorry

/-- **Equality case of the Lebesgue-area Wulff inequality, literal hull form.** For compact `W` with
`0` in its interior and a closed walk `L` with nonnegative lengths and positive shoelace sum, equality
`(2A(L)) · (2|W|) = E_W(L)²` implies that `W` is the vertex hull of an admissible convex closed polygon
`T` whose facet directions contain those of `L`, that the per-direction lengths of `L` are `k yᵢ` with
`k > 0`, and that `convexHull(vertices of L) = c + k • W` for some `c`. -/
theorem wulff_body_volume_energy_eq_translate (W : Set (ℝ × ℝ)) (hWc : IsCompact W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L))
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) =
      wulffWalkSetEnergy W L ^ 2) :
    ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (k : ℝ) (c : ℝ × ℝ),
      WulffPolyAngles (T.map Prod.fst) ∧ (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
      W = convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      0 < k ∧ (∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2) ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts v L} = c +ᵥ k • W := by
  sorry

end Coelestis.Surface
