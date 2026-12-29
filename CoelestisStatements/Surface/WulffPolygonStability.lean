import CoelestisStatements.Surface.WulffCurveAbsCont

/-!
# SF-09 · Quantitative stability of the polygonal Wulff inequality

**Theory.** Stability of the planar crystalline Wulff inequality for an admissible convex Wulff
polygon `W` (edge lengths `yᵢ` on admissible facet directions `dᵢ`, rounds 1–12). On closed
edge-length vectors the area is the quadratic form `Q` and the energy the mixed form `B(·, y)`;
Minkowski's inequality `Q(x) Q(y) ≤ B(x,y)²` (SF-09.1) has equality only for `x = λy` (SF-09.6).

**Results.**
* `wulff_polygon_minkowski_stability`: there is `c > 0`, depending only on the facet directions and
  on `y`, such that every closed length vector `x` (signed lengths allowed) on the same directions
  satisfies `c ∑ᵢ (Q(y) xᵢ − B(x,y) yᵢ)² ≤ Q(y) (B(x,y)² − Q(x) Q(y))`; with `λ = B/Q(y)`:
  `∑ (xᵢ − λyᵢ)² ≤ (B² − Q(x)Q(y)) / (c Q(y))`.
* `wulff_walk_deficit_stability`: for `W` the convex hull of the vertices of the Wulff polygon and
  every closed walk `L` (non-negative lengths, arbitrary directions) there are facet lengths `x`
  (closed, `xᵢ ≥ 0`, the facet reduction of `L` followed by its convex rearrangement) with
  `E_W(L) = B(x,y)`, `2A(L) ≤ Q(x)`, and the Wulff deficit `D = E_W(L)² − 2A(L)·2|W|` controls both
  the distance of `x` from the ray of `y`, `c ∑ (2|W| xᵢ − E yᵢ)² ≤ 2|W| D`, and the area gap,
  `2|W| (Q(x) − 2A(L)) ≤ D`. `|W|` is the Lebesgue measure.

**Assumptions.** Facet angles admissible (`WulffPolyAngles`), `W` closed with `Q(y) > 0` (and
`yᵢ ≥ 0`, `W` the vertex hull, for the walk form); competitors closed; walk lengths `≥ 0`.

**Not covered.** Hausdorff closeness of the competitor (or its vertex hull) to `c + kW`: the deficit
controls the reduced length vector and the area gap to the convex rearrangement, but turning a small
rearrangement gap into Hausdorff closeness of a non-convex walk is not proved; non-polygonal `W`;
curves (the equality characterisation of SF-09.17 remains open); dimension three.

**Proof sketch.** Write `z = Q(y)x − B y`; then `B(z,y) = 0` and `Q(z) = −Q(y)(B² − Q(x)Q(y))`.
By SF-09.1 and SF-09.6, `Q < 0` on the nonzero closed vectors with `B(·,y) = 0`, so `Q` attains a
negative maximum `−c` on the compact set of such vectors with `∑ zᵢ² = 1`; homogeneity gives
`−Q(z) ≥ c ∑ zᵢ²`. Length vectors are coordinates `ℕ → ℝ` read off the facet list (`wmsL`).
For walks: facet reduction (`wulff_walk_facet_reduction`), rearrangement (`wulff_walk_area_le`), the set form of the energy
(`wulff_halfplanes_eq_convexHull`, round 6) and `|W| = Q(y)/2` (`wulff_polygon_volume_eq`).

Catalogue: SF-09 (unnumbered `wulff_polygon_minkowski_stability`, `wulff_walk_deficit_stability`; helpers `wms*` unnumbered).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffPolygonStability.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory

/-- **Quantitative Minkowski inequality for polygons (stability of SF-09.1/SF-09.6).** For
admissible facet angles and a closed `y` with `Q(y) > 0` there is `c > 0` such that every closed
length vector `x` on the same angles (lengths of any sign) satisfies
`c ∑ᵢ (Q(y) xᵢ − B(x,y) yᵢ)² ≤ Q(y) (B(x,y)² − Q(x) Q(y))`. -/
theorem wulff_polygon_minkowski_stability (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hY : wulffPolyYSum T = 0)
    (hW : 0 < wulffPolyMixed (wulffPolyDiagY T)) :
    ∃ c : ℝ, 0 < c ∧ ∀ T' : List (ℝ × ℝ × ℝ),
      T'.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) →
      wulffPolyXSum T' = 0 →
      c * (T'.map fun t => (wulffPolyMixed (wulffPolyDiagY T) * t.2.1 -
          wulffPolyMixed T' * t.2.2) ^ 2).sum ≤
        wulffPolyMixed (wulffPolyDiagY T) *
          (wulffPolyMixed T' ^ 2 - wulffPolyMixed (wulffPolyDiagX T') *
            wulffPolyMixed (wulffPolyDiagY T)) := by
  sorry

/-- **Deficit controls the reduced lengths and the rearrangement gap (stability for closed
walks).** Let `W` be the vertex hull of an admissible convex closed Wulff polygon of positive
area. There is `c > 0` such that for every closed walk `L` with nonnegative lengths and arbitrary
edge directions there are facet lengths `xᵢ ≥ 0` on the facet list of `W` (closed) with
`E_W(L) = B(x,y)`, `2A(L) ≤ Q(x)`, and, writing `D = E_W(L)² − 2A(L)·2|W|`,
`c ∑ᵢ (2|W| xᵢ − E_W(L) yᵢ)² ≤ 2|W| D` and `2|W| (Q(x) − 2A(L)) ≤ D`. -/
theorem wulff_walk_deficit_stability (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (W : Set (ℝ × ℝ)) (hWdef : W = convexHull ℝ {u | u ∈ wulffPolyVerts w T}) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      wulffWalkSum L = 0 →
      ∃ T' : List (ℝ × ℝ × ℝ),
        T'.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) ∧
        (∀ t ∈ T', 0 ≤ t.2.1) ∧ wulffPolyXSum T' = 0 ∧
        wulffWalkSetEnergy W L = wulffPolyMixed T' ∧
        wulffPolyShoelace v (wulffWalkEdges L) ≤ wulffPolyShoelace v (wulffPolyEdgesX T') ∧
        c * (T'.map fun t => (2 * (volume W).toReal * t.2.1 -
            wulffWalkSetEnergy W L * t.2.2) ^ 2).sum ≤
          2 * (volume W).toReal * (wulffWalkSetEnergy W L ^ 2 -
            wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal)) ∧
        2 * (volume W).toReal * (wulffPolyShoelace v (wulffPolyEdgesX T') -
            wulffPolyShoelace v (wulffWalkEdges L)) ≤
          wulffWalkSetEnergy W L ^ 2 -
            wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) := by
  sorry


/-! Proof-only definitions of the proof file, mirrored verbatim (landing 2026-12-28) so that both
trees declare the same definitions. No theorem statement uses them. -/

section ProofOnlyMirror

open Real
open Set MeasureTheory

/-- The facet list with angles `φs` and lengths `x i`, `y i` read from index `0`. -/
def wmsL : List ℝ → (ℕ → ℝ) → (ℕ → ℝ) → List (ℝ × ℝ × ℝ)
  | [], _, _ => []
  | a :: l, x, y => (a, x 0, y 0) :: wmsL l (fun i => x (i + 1)) (fun i => y (i + 1))

/-- Edge sum `∑ xᵢ dᵢ`. -/
noncomputable def wmsS : List ℝ → (ℕ → ℝ) → ℝ × ℝ
  | [], _ => 0
  | a :: l, x => x 0 • wulffPolyDir a + wmsS l (fun i => x (i + 1))

/-- `∑ xᵢ²` over the indices of `φs`. -/
def wmsN : List ℝ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | _ :: l, x => x 0 ^ 2 + wmsN l (fun i => x (i + 1))

/-- The mixed form `B(x, y)` on the facet list. -/
noncomputable def wmsM (φs : List ℝ) (x y : ℕ → ℝ) : ℝ := wulffPolyMixed (wmsL φs x y)

end ProofOnlyMirror

end Coelestis.Surface
