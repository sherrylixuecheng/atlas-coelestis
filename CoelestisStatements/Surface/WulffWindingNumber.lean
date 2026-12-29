import CoelestisStatements.Surface.WulffHullAreaGap

/-!
# SF-09 · Winding number of a closed polygonal path and the hull area floor

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffHullAreaGap`. For a closed
facet walk `L` (vertices `wulffWalkVerts v L`, shoelace sum `S = S(L)`, per-direction lengths `x`,
`Q(x)` the shoelace sum of the convex rearrangement, `δ = Q(x) − S`, vertex hull `K`), round 22
reduced the run-free hull stability to a hull area floor `S − f(δ) ≤ 2|K|`. This module builds the
winding-number function `w` of the walk and proves the step "floor from the winding inequality":
`2|K| ≥ S − δ/2` follows from the crystalline inequality `2 ∫ w² ≤ Q(x)`.

**Definition.** For a polygonal path through the points `vs`, `wulffWinding vs p ∈ ℤ` is the signed
number of crossings of the upward vertical ray from `p` with the segments: a segment `a → b`
counts `+1` if `b.1 ≤ p.1 < a.1` and `p` lies strictly below the line through `a, b`, `−1` if
`a.1 ≤ p.1 < b.1` and `p` lies below it, and `0` otherwise (vertical segments count `0`). It is
integer valued by construction and Lebesgue measurable.

**Results.**
* `wulff_winding_eventually_eq`: for a closed path, `w` is constant near every point off the path.
* `wulff_winding_eq_zero_of_not_mem_hull`: for a closed path, `w = 0` off the convex hull of the
  points (and, as a helper, outside the sup-norm ball containing them).
* `wulff_walk_winding_integral` (shoelace): for a closed walk `w` is integrable and `2 ∫ w = S(L)`.
* `wulff_winding_level_sets` (layer cake): the level sets `{w ≥ j}`, `{w ≤ −j}` (`j ≥ 1`) are
  measurable subsets of the hull and, with `N` segments,
  `∫ w² = ∑_{j=1}^{N} (2j − 1)(|{w ≥ j}| + |{w ≤ −j}|)`, `∫ w = ∑_{j=1}^{N} (|{w ≥ j}| − |{w ≤ −j}|)`.
* `wulff_winding_sq_le_of_level_energies`: if `Q > 0` and numbers `E^±ⱼ ≥ 0` satisfy
  `2Q |{w ≥ j}| ≤ (E⁺ⱼ)²`, `2Q |{w ≤ −j}| ≤ (E⁻ⱼ)²` and `∑ (E⁺ⱼ + E⁻ⱼ) ≤ Q`, then `2 ∫ w² ≤ Q` (via the
  nested-area inequality `∑ (2j − 1) aⱼ ≤ (∑ √aⱼ)²` for `a₁ ≥ a₂ ≥ ⋯ ≥ 0`).
* `wulff_walk_hull_floor_of_winding`: for a closed walk, `3 S ≤ 2 ∫ w² + 4 |K|`, i.e.
  `S − 2|K| ≤ (2 ∫ w² − S)/2` (from the integer inequality `3n ≤ n² + 2`).
* `wulff_walk_hull_stable_of_area_floor_uniform`: round 22's conditional hull stability with the
  constant uniform over `|xᵢ| ≤ M`, `Q(x) ≥ σ > 0` (from `wulff_walk_circumscribed_near_rearrangement_uniform`).
* `wulff_walk_hull_stable_of_winding_ineq`: the same, with the floor hypothesis replaced by
  `2 ∫ w² ≤ Q(x)` and `Q(x) < 3S` (floor `f = δ/2`).

**Assumptions.** Closed paths (last point equal to the first); for the local constancy, a point on
no segment. For the conditional theorems, the hypotheses of `wulff_walk_area_le`, `S > 0`, the family bounds
`|xᵢ| ≤ M`, `Q(x) ≥ σ > 0`, and either the floor or the winding inequality.

**Not covered.** The crystalline inequality `2 ∫ w² ≤ Q(x)` itself (numerically supported, round
22). By `wulff_winding_sq_le_of_level_energies` it reduces to a decomposition of the walk: closed
walks `L^±ⱼ` made of pieces of the edges of `L` (each piece used once), bounding `{w ≥ j}` resp.
`{w ≤ −j}` with `S(L^±ⱼ) = ±2|level set|`; then `E^±ⱼ` = their energies against `W = R(L)`
(additive, total `E_W(L) = Q(x)`) and the Wulff inequality for closed walks with arbitrary
directions (round 6) gives `2Q|level set| ≤ (E^±ⱼ)²`. That decomposition (splitting edges at
crossings, the jump `±1` of `w` across an edge, Euler decomposition) is not formalized. Hence the
hull area floor and the unconditional run-free hull stability remain open. The winding number is
not identified with `Complex`/covering-space notions of degree; only the properties above are
proved.

**Proof sketch.** Telescoping over consecutive points: `[b.1 ≤ t] − [a.1 ≤ t]` sums to `0` along a
closed path. Local constancy: near `p` every bracket and every "below the line" test is constant,
except brackets of vertices with abscissa `p.1`; to the right of `p` the count equals `w(p)`, to the
left it equals the count with strict brackets, and the difference of the two is a telescoping sum
of `[v.1 = p.1, p.2 < v.2]`, so it vanishes (a vertical segment through the line is handled by
`p ∉ segment`). Zero off the hull: separate `p` from the hull by a linear functional `f`, move `p`
along `d = ∇f`; the ray stays off the hull, `w` is continuous (locally constant) along it, hence
constant, and it is `0` far out. Shoelace: below a height `y0` under all points, each segment
contributes `±` the indicator of the region between `y0` and its line over a half-open abscissa
interval; Tonelli (`Measure.prod_apply`) gives the trapezoid area `(a.1 − b.1)((a.2 + b.2)/2 − y0)`,
and these sum to `S/2` by telescoping. Layer cake: `n² = ∑_{j<N} (2j + 1)[j < |n|]` for `|n| ≤ N`.
Floor: integrate `3w ≤ w² + 2·1_K` (integer inequality on `K`, `w = 0` off `K`). Level-set
energies: `√(2Q) ∑ √a^±ⱼ ≤ ∑ E^±ⱼ ≤ Q`, square, and the nested-area inequality (induction,
`∑_{j<m} √aⱼ ≥ m √aₘ`).

Catalogue: SF-09.

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffWindingNumber.lean`.

-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology

/-- Height at abscissa `t` of the line through `a` and `b` (any value if `a.1 = b.1`). -/
noncomputable def wulffEdgeHeight (a b : ℝ × ℝ) (t : ℝ) : ℝ :=
  a.2 + (t - a.1) / (b.1 - a.1) * (b.2 - a.2)

/-- Signed crossing of the upward vertical ray from `p` with the edge `a → b`: `+1` if the edge
runs leftwards over `p` (half-open abscissa range `b.1 ≤ p.1 < a.1`), `-1` if it runs rightwards
over `p` (`a.1 ≤ p.1 < b.1`), `0` otherwise (in particular for vertical edges). -/
noncomputable def wulffEdgeCrossing (a b p : ℝ × ℝ) : ℤ :=
  ((if b.1 ≤ p.1 then 1 else 0) - (if a.1 ≤ p.1 then 1 else 0)) *
    (if p.2 < wulffEdgeHeight a b p.1 then 1 else 0)

/-- Winding number of the polygonal path through the points `vs` (edges between consecutive points)
around `p`, as the signed number of crossings of the upward vertical ray from `p`. For a closed
path and `p` off the path it is the usual winding number. -/
noncomputable def wulffWinding (vs : List (ℝ × ℝ)) (p : ℝ × ℝ) : ℤ :=
  ((vs.zip vs.tail).map fun e => wulffEdgeCrossing e.1 e.2 p).sum

/-- **The winding number is locally constant off the path.** For a closed path and a point `p`
on none of its segments, the winding number is constant on a neighbourhood of `p`. -/
theorem wulff_winding_eventually_eq (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (hcl : vs.getLastD a = a)
    (p : ℝ × ℝ) (hp : ∀ e ∈ (a :: vs).zip vs, p ∉ segment ℝ e.1 e.2) :
    ∀ᶠ q in 𝓝 p, wulffWinding (a :: vs) q = wulffWinding (a :: vs) p := by
  sorry

/-- **The winding number vanishes off the convex hull.** For a closed path and a point outside the
convex hull of its points, the winding number is `0`. -/
theorem wulff_winding_eq_zero_of_not_mem_hull (a : ℝ × ℝ) (vs : List (ℝ × ℝ))
    (hcl : vs.getLastD a = a) (p : ℝ × ℝ) (hp : p ∉ convexHull ℝ {u | u ∈ a :: vs}) :
    wulffWinding (a :: vs) p = 0 := by
  sorry

/-- **Shoelace formula for closed facet walks.** For a closed walk the winding number `w` of its
vertex path is integrable and `2 ∫ w = S(L)`. -/
theorem wulff_walk_winding_integral (v : ℝ × ℝ) (L : List (ℝ × ℝ)) (hcl : wulffWalkSum L = 0) :
    Integrable (fun p => (wulffWinding (wulffWalkVerts v L) p : ℝ)) ∧
      2 * ∫ p, (wulffWinding (wulffWalkVerts v L) p : ℝ) =
        wulffPolyShoelace v (wulffWalkEdges L) := by
  sorry

/-- **Level sets of the winding number (layer cake).** For a closed path with `N` segments,
`K` the convex hull of its points, the level sets `{w ≥ j}` and `{w ≤ −j}` (`j ≥ 1`) are
measurable subsets of `K`, and
`∫ w² = ∑_{j=1}^{N} (2j − 1) (|{w ≥ j}| + |{w ≤ −j}|)`, `∫ w = ∑_{j=1}^{N} (|{w ≥ j}| − |{w ≤ −j}|)`. -/
theorem wulff_winding_level_sets (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (hcl : vs.getLastD a = a) :
    (∀ j : ℤ, 1 ≤ j →
      MeasurableSet {p | j ≤ wulffWinding (a :: vs) p} ∧
      MeasurableSet {p | wulffWinding (a :: vs) p ≤ -j} ∧
      {p | j ≤ wulffWinding (a :: vs) p} ⊆ convexHull ℝ {u | u ∈ a :: vs} ∧
      {p | wulffWinding (a :: vs) p ≤ -j} ⊆ convexHull ℝ {u | u ∈ a :: vs}) ∧
    ∫ p, (wulffWinding (a :: vs) p : ℝ) ^ 2 =
      ∑ j ∈ Finset.range vs.length, (2 * ((j : ℝ) + 1) - 1) *
        ((volume {p | (j : ℤ) + 1 ≤ wulffWinding (a :: vs) p}).toReal +
          (volume {p | wulffWinding (a :: vs) p ≤ -((j : ℤ) + 1)}).toReal) ∧
    ∫ p, (wulffWinding (a :: vs) p : ℝ) =
      ∑ j ∈ Finset.range vs.length,
        ((volume {p | (j : ℤ) + 1 ≤ wulffWinding (a :: vs) p}).toReal -
          (volume {p | wulffWinding (a :: vs) p ≤ -((j : ℤ) + 1)}).toReal) := by
  sorry

/-- **The winding inequality from level-set energies.** For a closed path with `N` segments and
winding number `w`, let `Q > 0` and let `E⁺ⱼ, E⁻ⱼ ≥ 0` (`j < N`) satisfy the Wulff inequalities
`2 Q |{w ≥ j + 1}| ≤ (E⁺ⱼ)²`, `2 Q |{w ≤ −(j + 1)}| ≤ (E⁻ⱼ)²` and `∑ⱼ (E⁺ⱼ + E⁻ⱼ) ≤ Q`. Then
`2 ∫ w² ≤ Q`. (For a facet walk, `E^±ⱼ` are the energies, against `W = R(L)` with `2|W| = Q(x)`, of
closed walks bounding the level sets, made of pieces of the walk.) -/
theorem wulff_winding_sq_le_of_level_energies (a : ℝ × ℝ) (vs : List (ℝ × ℝ))
    (hcl : vs.getLastD a = a) (Q : ℝ) (hQ : 0 < Q) (EP EN : ℕ → ℝ)
    (hE : ∀ j < vs.length, 0 ≤ EP j ∧ 0 ≤ EN j ∧
      2 * Q * (volume {p | (j : ℤ) + 1 ≤ wulffWinding (a :: vs) p}).toReal ≤ EP j ^ 2 ∧
      2 * Q * (volume {p | wulffWinding (a :: vs) p ≤ -((j : ℤ) + 1)}).toReal ≤ EN j ^ 2)
    (hsum : (∑ j ∈ Finset.range vs.length, (EP j + EN j)) ≤ Q) :
    2 * (∫ p, (wulffWinding (a :: vs) p : ℝ) ^ 2) ≤ Q := by
  sorry

/-- **Hull floor from the winding number.** For a closed facet walk with vertex hull `K`, the
square of the winding number is integrable and `3 S(L) ≤ 2 ∫ w² + 4 |K|`, i.e.
`S − 2|K| ≤ (2 ∫ w² − S)/2`. Hence the hull area floor `2|K| ≥ S − δ/2` follows from
`2 ∫ w² ≤ Q(x)`. -/
theorem wulff_walk_hull_floor_of_winding (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hcl : wulffWalkSum L = 0) :
    Integrable (fun p => (wulffWinding (wulffWalkVerts v L) p : ℝ) ^ 2) ∧
      3 * wulffPolyShoelace v (wulffWalkEdges L) ≤
        2 * (∫ p, (wulffWinding (wulffWalkVerts v L) p : ℝ) ^ 2) +
          4 * (volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal := by
  sorry

/-- **Run-free hull stability, conditional on the hull area floor, with a uniform constant.** For
admissible angles `φs`, a box bound `M` and a floor `σ > 0` there is `C > 0` such that for every
facet list `T` on `φs` with `|xᵢ| ≤ M` and `Q(x) ≥ σ`, every closed facet walk with lengths `x`
(hypotheses of `wulff_walk_area_le`), `S(L) > 0`, and an area floor `S − f ≤ 2|K|` with `S − f > 0` (`K` the vertex
hull) has a circumscribed facet polygon `P_H` (lengths `zᵢ ≥ 0`, `wulff_walk_circumscribed_facet_polygon`) with
`Q(z) Q(x) ≤ (S + |T|δ/2)²`, and for `λ = B(x,z)/Q(x)`, `η = ∑ᵢ |zᵢ − λ xᵢ|`:
`C η² ≤ (S + |T|δ/2)² − (S − f) Q(x)`; every point of `K` is within `η` of `(w − λ v') + λ R(L)`, and
every point of `(w − λ v') + λ R(L)` is within `η + 4 (∑ zᵢ) √((Q(z) − (S − f))/(S − f))` of `K`
(sup norm). The floor is a hypothesis. -/
theorem wulff_walk_hull_stable_of_area_floor_uniform (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)) (f : ℝ), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      0 < wulffPolyShoelace v (wulffWalkEdges L) - f →
      wulffPolyShoelace v (wulffWalkEdges L) - f ≤
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal →
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧
        wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T) ≤
          (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
            (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 ∧
        ∀ lam η : ℝ, lam = wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) →
          η = (Z.map fun t => |t.2.2 - lam * t.2.1|).sum →
          C * η ^ 2 ≤
            (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              (wulffPolyShoelace v (wulffWalkEdges L) - f) * wulffPolyMixed (wulffPolyDiagX T) ∧
          (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
              ‖k - ((w - lam • v') + lam • q)‖ ≤ η) ∧
          (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
            ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
              ‖k - ((w - lam • v') + lam • q)‖ ≤ η + 4 * (Z.map fun t => t.2.2).sum *
                Real.sqrt ((wulffPolyShoelace w (wulffPolyEdgesY Z) -
                  (wulffPolyShoelace v (wulffWalkEdges L) - f)) /
                  (wulffPolyShoelace v (wulffWalkEdges L) - f))) := by
  sorry

/-- **Run-free hull stability, conditional on the winding-number inequality.** Under the
hypotheses of `wulff_walk_hull_stable_of_area_floor_uniform` without the floor, but with the
crystalline inequality `2 ∫ w² ≤ Q(x)` for the winding number `w` of the walk and `Q(x) < 3 S(L)`,
the hull area floor `S − δ/2 ≤ 2|K|` holds (`δ = Q(x) − S`), and so does the conclusion of
`wulff_walk_hull_stable_of_area_floor_uniform` with `f = δ/2`. The winding inequality is the one
input not proved here. -/
theorem wulff_walk_hull_stable_of_winding_ineq (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      wulffPolyMixed (wulffPolyDiagX T) < 3 * wulffPolyShoelace v (wulffWalkEdges L) →
      2 * (∫ p, (wulffWinding (wulffWalkVerts v L) p : ℝ) ^ 2) ≤ wulffPolyMixed (wulffPolyDiagX T) →
      wulffPolyShoelace v (wulffWalkEdges L) - (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 ≤
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ∧
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧
        wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T) ≤
          (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
            (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 ∧
        ∀ lam η : ℝ, lam = wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) →
          η = (Z.map fun t => |t.2.2 - lam * t.2.1|).sum →
          C * η ^ 2 ≤
            (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              (wulffPolyShoelace v (wulffWalkEdges L) -
          (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) *
                wulffPolyMixed (wulffPolyDiagX T) ∧
          (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
              ‖k - ((w - lam • v') + lam • q)‖ ≤ η) ∧
          (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
            ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
              ‖k - ((w - lam • v') + lam • q)‖ ≤ η + 4 * (Z.map fun t => t.2.2).sum *
                Real.sqrt ((wulffPolyShoelace w (wulffPolyEdgesY Z) -
                  (wulffPolyShoelace v (wulffWalkEdges L) -
          (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2)) /
                  (wulffPolyShoelace v (wulffWalkEdges L) -
          (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2))) := by
  sorry


/-! Proof-only definitions of the proof file, mirrored verbatim (landing 2026-12-28) so that both
trees declare the same definitions. No theorem statement uses them. -/

section ProofOnlyMirror

open Real
open scoped Pointwise
open Set MeasureTheory Filter Topology

/-- Crossing with strict brackets (the limit from the left). -/
noncomputable def wwnCrossLt (a b p : ℝ × ℝ) : ℤ :=
  ((if b.1 < p.1 then 1 else 0) - (if a.1 < p.1 then 1 else 0)) *
    (if p.2 < wulffEdgeHeight a b p.1 then 1 else 0)

/-- The region under the edge `a → b` above height `y0`, over the abscissae `[lo, hi)`. -/
def wwnRegion (a b : ℝ × ℝ) (y0 lo hi : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico lo hi ∧ p.2 ∈ Ico y0 (wulffEdgeHeight a b p.1)}

/-- The signed contribution of the edge `a → b` to the winding number, cut at height `y0`. -/
noncomputable def wwnF (a b : ℝ × ℝ) (y0 : ℝ) : ℝ × ℝ → ℝ :=
  (wwnRegion a b y0 b.1 a.1).indicator 1 - (wwnRegion a b y0 a.1 b.1).indicator 1

end ProofOnlyMirror

end Coelestis.Surface
