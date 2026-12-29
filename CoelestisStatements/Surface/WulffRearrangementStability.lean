import CoelestisStatements.Surface.WulffPolygonStability

/-!
# SF-09 · Approximate equality in the rearrangement inequality; continuity of the convex polygon

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffWalkConvexPosition`: an
admissible facet list `T`, a closed walk `L = [(ψₖ, ℓₖ)]` with `ℓₖ ≥ 0`, edges in facet directions and
per-direction lengths `xᵢ`; `S(L)` its shoelace sum (twice its signed area) and `Q(x)` the shoelace
sum of its convex rearrangement, so `Q(x) − S(L) ≥ 0` (`wulff_walk_area_le`). Rounds 11–12 treat `Q(x) = S(L)`.
This module gives the estimates that hold when `δ = Q(x) − S(L)` is only small, and the continuous
dependence of a convex polygon on its edge lengths.

**Results.**
* `wulff_walk_block_deficit`: for consecutive blocks `B`, `C` of `L`, `2 (∑B) × (∑C) ≥ −δ`.
* `wulff_walk_near_convex_position`: every ordered vertex triple has `2 (q − p) × (r − q) ≥ −δ`.
* `wulff_walk_near_support_line`: an edge `ℓ d` starting at the vertex `p` and any vertex `u`
  satisfy `2 ℓ (⟨u, n⟩ − ⟨p, n⟩) ≤ δ` (`⟨u, n⟩ = u × d`): the edge lies within `δ / (2ℓ)` of a
  supporting line of the vertex set.
* `wulff_walk_hull_energy_gap`: with `K` the vertex hull, `S(L) ≤ E_K(L) ≤ S(L) + N δ / 2`, `N` the
  number of edges of `L` (quantitative `wulff_walk_eq_hull_energy`).
* `wulff_poly_hull_lipschitz`: two polygons on the same angle list with length vectors `x`, `y`
  and first vertices `a`, `b`: every point of the vertex hull of the `x`-polygon is within
  `η = ‖a − λb‖ + ∑ᵢ |xᵢ − λyᵢ|` of `λ` times a point of the vertex hull of the `y`-polygon, and
  conversely (Hausdorff distance `≤ η` between the hull of `x` and `λ` times the hull of `y`).
* `wulff_walk_rearrangement_near_wulff`: for `W` the vertex hull of an admissible Wulff polygon of
  positive area there is `C > 0` such that the convex rearrangement `R(L)` of every closed walk
  (facet-reduced, lengths `xᵢ` as in `wulff_walk_deficit_stability`), placed at `λw`, `λ = E_W(L)/(2|W|)`, is within `η`
  of `λW` in Hausdorff distance, with `C η² ≤ D = E_W(L)² − 2A(L)·2|W|`.

**Norm.** `‖·‖` on `ℝ × ℝ` is Mathlib's product (sup) norm; it is within a factor `√2` of the
Euclidean norm, so the Hausdorff statements hold for the Euclidean distance with `√2 η`.

**Not covered.** Closeness of the *vertices of a non-convex walk* to `∂(c + R(L))` when `δ` is small
(the stability of the rearrangement equality `wulff_poly_hull_translate` itself): the estimates here bound each
edge's distance from a supporting line by `δ/(2ℓ)` only, which degenerates for short edges, and the
energy gap carries the number of edges. Hence also the Hausdorff convergence of walks with Wulff
deficit `→ 0` to `∂(c + kW)` is not stated.

**Proof sketch.** Exchanging two consecutive blocks keeps the per-direction lengths and changes the
shoelace sum by `−2 (∑B) × (∑C)`; `wulff_walk_area_le` bounds the exchanged walk by `Q(x)`. A vertex triple and an
edge with a later or earlier vertex are such block pairs. The support function of the hull is
bounded through the half-plane containing all vertices, and `S(L) = ∑ₖ ℓₖ ⟨pₖ, nₖ⟩`. Polygon vertices
are `a + ∑_{i<j} xᵢ dᵢ` with `‖dᵢ‖ ≤ 1`; closeness of generating points passes to convex hulls
because `{p | ∃ q ∈ conv Q, ‖p − λq‖ ≤ η}` is convex. For the last result, `wulff_walk_deficit_stability` gives
`c ∑(2|W| xᵢ − E yᵢ)² ≤ 2|W| D`, and Cauchy–Schwarz gives `η² ≤ n ∑ (xᵢ − λyᵢ)²`.

Catalogue: SF-09 (numbering proposed after `wulff_walk_deficit_stability`).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffRearrangementStability.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory

/-- **Block exchange bound.** For a closed walk with nonnegative lengths and edges in the admissible
facet directions of `T`, with per-direction lengths `xᵢ`, any two consecutive blocks `B`, `C` satisfy
`−(Q(x) − S(L)) ≤ 2 (∑B) × (∑C)`. -/
theorem wulff_walk_block_deficit (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (A B C D : List (ℝ × ℝ)) (hsplit : L = A ++ (B ++ (C ++ D))) :
    -(wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) ≤
      2 * wulffPolyCross (wulffWalkSum B) (wulffWalkSum C) := by
  sorry

/-- **Approximate convex position.** Under the hypotheses of `wulff_walk_block_deficit`, every three
vertices `p, q, r` taken in walk order satisfy `−(Q(x) − S(L)) ≤ 2 (q − p) × (r − q)`. -/
theorem wulff_walk_near_convex_position (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) :
    ∀ p q r : ℝ × ℝ, [p, q, r].Sublist (wulffWalkVerts v L) →
      -(wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) ≤
        2 * wulffPolyCross (q - p) (r - q) := by
  sorry

/-- **Approximate supporting lines.** Under the hypotheses of `wulff_walk_block_deficit`, an edge
`e = (ψ, ℓ)` starting at the vertex `p = v + ∑A` and every vertex `u` of the walk satisfy
`2 ℓ (u × d − p × d) ≤ Q(x) − S(L)`, `d = (cos ψ, sin ψ)`. -/
theorem wulff_walk_near_support_line (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (A : List (ℝ × ℝ)) (e : ℝ × ℝ) (C : List (ℝ × ℝ)) (hsplit : L = A ++ e :: C) :
    ∀ u ∈ wulffWalkVerts v L,
      2 * e.2 * (wulffPolyCross u (wulffPolyDir e.1) -
          wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1)) ≤
        wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) := by
  sorry

/-- **Energy against the own vertex hull, quantitative.** Under the hypotheses of
`wulff_walk_block_deficit`, with `K` the convex hull of the vertices of `L`:
`S(L) ≤ E_K(L) ≤ S(L) + N (Q(x) − S(L)) / 2`, `N` the number of edges of `L`. -/
theorem wulff_walk_hull_energy_gap (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) ≤
        wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ∧
      wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ≤
        wulffPolyShoelace v (wulffWalkEdges L) + L.length *
          (wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 := by
  sorry

/-- **The convex polygon depends Lipschitz-continuously on its lengths (Hausdorff form).** For an
entry list `U = [(φᵢ, xᵢ, yᵢ)]`, first vertices `a`, `b` and `λ : ℝ`, put
`η = ‖a − λ b‖ + ∑ᵢ |xᵢ − λ yᵢ|`. Every point of the vertex hull of the polygon with lengths `xᵢ`
started at `a` is within `η` of `λ q` for a point `q` of the vertex hull of the polygon with lengths
`yᵢ` started at `b`, and every such `q` has a point of the first hull within `η` of `λ q`. -/
theorem wulff_poly_hull_lipschitz (lam : ℝ) (U : List (ℝ × ℝ × ℝ)) (a b : ℝ × ℝ) :
    (∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts a (wulffPolyDiagX U)},
      ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts b U},
        ‖p - lam • q‖ ≤ ‖a - lam • b‖ + (U.map fun t => |t.2.1 - lam * t.2.2|).sum) ∧
    (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts b U},
      ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts a (wulffPolyDiagX U)},
        ‖p - lam • q‖ ≤ ‖a - lam • b‖ + (U.map fun t => |t.2.1 - lam * t.2.2|).sum) := by
  sorry

/-- **The convex rearrangement of a nearly optimal walk is Hausdorff-close to a dilate of `W`.**
Let `W` be the vertex hull of an admissible convex closed Wulff polygon of positive area. There is
`C > 0` such that for every closed walk `L` with nonnegative lengths there are facet lengths
`xᵢ ≥ 0` on the facet list of `W` (closed, with `E_W(L) = B(x,y)` and `2A(L) ≤ Q(x)`, as in `wulff_walk_deficit_stability`)
for which, with `λ = E_W(L)/(2|W|)`, `η = ∑ᵢ |xᵢ − λ yᵢ|` and `D = E_W(L)² − 2A(L)·2|W|`:
`C η² ≤ D`, and the vertex hull of the convex polygon with lengths `xᵢ` started at `λ w` and `λ W`
are within Hausdorff distance `η` (in the form of `wulff_poly_hull_lipschitz`). -/
theorem wulff_walk_rearrangement_near_wulff (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (W : Set (ℝ × ℝ)) (hWdef : W = convexHull ℝ {u | u ∈ wulffPolyVerts w T}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      wulffWalkSum L = 0 →
      ∃ T' : List (ℝ × ℝ × ℝ),
        T'.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) ∧
        (∀ t ∈ T', 0 ≤ t.2.1) ∧ wulffPolyXSum T' = 0 ∧
        wulffWalkSetEnergy W L = wulffPolyMixed T' ∧
        wulffPolyShoelace v (wulffWalkEdges L) ≤ wulffPolyShoelace v (wulffPolyEdgesX T') ∧
        ∀ lam η : ℝ, lam = wulffWalkSetEnergy W L / (2 * (volume W).toReal) →
          η = (T'.map fun t => |t.2.1 - lam * t.2.2|).sum →
          C * η ^ 2 ≤ wulffWalkSetEnergy W L ^ 2 -
              wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) ∧
          (∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (lam • w) (wulffPolyDiagX T')},
            ∃ q ∈ W, ‖p - lam • q‖ ≤ η) ∧
          (∀ q ∈ W, ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (lam • w) (wulffPolyDiagX T')},
            ‖p - lam • q‖ ≤ η) := by
  sorry

end Coelestis.Surface
