import CoelestisStatements.Surface.WulffRunBoundedStability

/-!
# SF-09 · Run-free estimates for nearly optimal facet walks

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffRearrangementStability`: an
admissible facet list `T`, a closed walk `L = [(ψₖ, ℓₖ)]` with `ℓₖ ≥ 0`, edges in the facet
directions and per-direction lengths `xᵢ`; `S(L)` its shoelace sum (twice its signed area), `Q(x)` the
shoelace sum of its convex rearrangement and `δ = Q(x) − S(L) ≥ 0` (`wulff_walk_area_le`). Rounds 18–19 bound
the shape of `L` through `δ`, but with constants that grow with the number `N` of edges
(`E_K(L) ≤ S + Nδ/2`, `wulff_walk_hull_energy_gap`) or under a bound on `N` (`wulff_walk_runbounded_hull_stable`/`wulff_walk_runbounded_vertex_near_boundary`). Walks coming from inscribed
polygons of curves with curved arcs have unboundedly many runs, so this module proves estimates in
which `N` does not occur.

**Results.**
* `wulff_walk_direction_moment_gap` (per-direction reinsertion): for every angle `φ`, `d = d(φ)`,
  and every vertex `u`, `2 (X_φ ⟨u⟩ − ∑_{ψₖ ∥ d} ℓₖ ⟨pₖ⟩) ≤ δ`, where `⟨p⟩ = p × d`, `pₖ` is the
  start vertex of edge `k` and `X_φ` the total length in direction `d`. Equivalently, the edges in
  direction `d` lie, in the `ℓ`-weighted mean, within `δ / (2X_φ)` of the supporting line of the
  vertex set with normal `n(φ)`.
* `wulff_walk_hull_energy_gap_facets`: with `K` the vertex hull,
  `S(L) ≤ E_K(L) ≤ S(L) + |T| δ / 2`; the number of facets `|T|` replaces the number of edges of
  `wulff_walk_hull_energy_gap`.
* `wulff_walk_runfree_vertex_slack`: for every `η > 0` and every vertex `u`, either all vertices are
  within `η` of `u`, or there is `b` with `‖b‖ > η` and `(w − u) × b ≤ δ/2 + 2η‖b‖` for every
  vertex `w`; i.e. `u` lies within `δ/(2η) + 2η` (choose `η = √δ / 2`: within `2√δ`) of a supporting
  line of the vertex set. No inward excursion of depth `≫ √δ` is possible, whatever the number of
  edges.
* `wulff_walk_merge_run` (helper, unnumbered): merging two consecutive edges of one direction keeps
  the shoelace sum, the edge sum, the per-direction lengths and the vertex hull.

**Assumptions.** Exactly those of `wulff_walk_area_le` (admissible `T`, `ℓₖ ≥ 0`, edges in facet directions,
per-direction lengths `xᵢ`, `L` closed); no bound on the number of edges or runs, no length bound,
no area floor.

**Not covered.** Hausdorff closeness of the vertex hull `K` to a translate `c + R(L)` of the convex
rearrangement uniformly in the number of edges (the run-free form of `wulff_walk_runbounded_hull_stable`): it needs in addition a
lower bound `2|K| ≥ S(L) − f(δ)` (a quantitative fan/winding bound) and Minkowski stability for the
circumscribed facet polygon of `K` against `R(L)` (`wulff_polygon_minkowski_stability` applies to it once its lengths are
identified). See the round-20 report.

**Proof sketch.** Write `F` for the edges not parallel to `d`. By induction,
`S(L) = S(F) + 2 ∑_{ψₖ ∥ d} ℓₖ ⟨pₖ⟩ − X_φ ⟨v + ∑F⟩`, and the heights `⟨pₖ⟩` depend only on the
`F`-edges before `k`. Reinserting all `d`-edges as one edge of length `X_φ` at the `F`-position of
`u` keeps the per-direction lengths and closedness, so `wulff_walk_area_le` bounds the new shoelace sum by `Q(x)`;
the difference is `2 (X_φ ⟨u⟩ − ∑ ℓₖ ⟨pₖ⟩)`. Summing over the facets, with `u` a maximising vertex
and the half-plane bound for the hull, gives the energy gap. For the vertex slack rotate the closed
walk to start at `u`, take the first vertex `w₀` with `‖w₀ − u‖ > η`, put `b = w₀ − u`, and apply the
block bound (round 18) to the block from `u` to `w₀` and each later block.

Catalogue: SF-09.

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffRunFreeStability.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set

/-- **Per-direction reinsertion (run-free).** Under the hypotheses of `wulff_walk_area_le`, for every angle `φ`
(`d = (cos φ, sin φ)`, `⟨p⟩ = p × d`) and every vertex `u`:
`2 (X_φ ⟨u⟩ − ∑_{ψₖ ∥ d} ℓₖ ⟨pₖ⟩) ≤ Q(x) − S(L)`, with `pₖ` the start vertex of edge `k` and `X_φ` the
total length of the edges parallel to `d`. No bound on the number of edges is used. -/
theorem wulff_walk_direction_moment_gap (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) (φ : ℝ) :
    ∀ u ∈ wulffWalkVerts v L,
      2 * (wulffWalkLength L φ * wulffPolyCross u (wulffPolyDir φ) -
        ((L.zip (wulffWalkVerts v L)).map fun q =>
          if wulffPolyDir q.1.1 = wulffPolyDir φ then q.1.2 * wulffPolyCross q.2 (wulffPolyDir φ)
          else 0).sum) ≤
        wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) := by
  sorry

/-- **Energy against the own vertex hull, run-free.** Under the hypotheses of `wulff_walk_area_le`, with `K` the
convex hull of the vertices: `S(L) ≤ E_K(L) ≤ S(L) + |T| (Q(x) − S(L)) / 2`, `|T|` the number of
facet entries (independent of the number of edges of `L`). -/
theorem wulff_walk_hull_energy_gap_facets (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) ≤
        wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ∧
      wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ≤
        wulffPolyShoelace v (wulffWalkEdges L) + T.length *
          (wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 := by
  sorry

/-- **Every vertex lies near a supporting line of the vertex set (run-free).** Under the hypotheses
of `wulff_walk_area_le`, for `η > 0` and every vertex `u`: either every vertex is within `η` of `u`, or there is
`b` with `‖b‖ > η` such that every vertex `w` satisfies `(w − u) × b ≤ (Q(x) − S(L))/2 + 2η‖b‖`
(sup norm). -/
theorem wulff_walk_runfree_vertex_slack (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (η : ℝ) (hη : 0 < η) :
    ∀ u ∈ wulffWalkVerts v L, (∀ w ∈ wulffWalkVerts v L, ‖w - u‖ ≤ η) ∨
      ∃ b : ℝ × ℝ, η < ‖b‖ ∧ ∀ w ∈ wulffWalkVerts v L,
        wulffPolyCross (w - u) b ≤
          (wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 +
            2 * η * ‖b‖ := by
  sorry

/-- **Merging a run.** Replacing two consecutive edges `(ψ, a)`, `(ψ', b)` of one direction
(`d(ψ') = d(ψ)`, `a, b ≥ 0`) by `(ψ, a + b)` keeps the shoelace sum, the edge sum, every
per-direction length and the convex hull of the vertices. -/
theorem wulff_walk_merge_run (v : ℝ × ℝ) (A C : List (ℝ × ℝ)) (ψ ψ' a b : ℝ)
    (hd : wulffPolyDir ψ' = wulffPolyDir ψ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    wulffPolyShoelace v (wulffWalkEdges (A ++ (ψ, a + b) :: C)) =
        wulffPolyShoelace v (wulffWalkEdges (A ++ (ψ, a) :: (ψ', b) :: C)) ∧
      wulffWalkSum (A ++ (ψ, a + b) :: C) = wulffWalkSum (A ++ (ψ, a) :: (ψ', b) :: C) ∧
      (∀ φ, wulffWalkLength (A ++ (ψ, a + b) :: C) φ =
        wulffWalkLength (A ++ (ψ, a) :: (ψ', b) :: C) φ) ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts v (A ++ (ψ, a + b) :: C)} =
        convexHull ℝ {u | u ∈ wulffWalkVerts v (A ++ (ψ, a) :: (ψ', b) :: C)} := by
  sorry

end Coelestis.Surface
