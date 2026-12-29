import CoelestisStatements.Surface.WulffRunFreeStability

/-!
# SF-09 · The circumscribed facet polygon of a facet walk

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffRunFreeStability`: an
admissible facet list `T` with angles `φᵢ`, a closed walk `L = [(ψₖ, ℓₖ)]` with `ℓₖ ≥ 0`, edges in
the facet directions and per-direction lengths `xᵢ`; `S(L)` its shoelace sum, `Q(x)` that of its
convex rearrangement `R(L)`, `δ = Q(x) − S(L) ≥ 0` (`wulff_walk_area_le`). `K` is the convex hull of the vertices
of `L` and `Hᵢ = h_K(φᵢ)` its support numbers in the facet directions.

**Results.**
* `wulff_walk_circumscribed_facet_polygon`: if `S(L) ≠ 0`, there is a convex closed polygon `P_H` on
  the facet angles of `T`, with lengths `zᵢ ≥ 0` and positive area, such that
  `conv(vertices of P_H) = {q : q × dᵢ ≤ Hᵢ for all i}` (the polygon cut out by the facet lines
  supporting `K`), `K ⊆ P_H`, `h_{P_H}(φᵢ) = Hᵢ`, `Q(z) = 2|P_H| ≥ 2|K|` with `|K|` the Lebesgue
  measure, `Q(z)` equals the diagonal mixed form, and the mixed form `B(x, z)` equals the energy
  `E_K(L) = ∑ ℓₖ h_K(ψₖ)` of the walk against its own vertex hull.
* `wulff_walk_circumscribed_stability`: for fixed admissible angles and lengths `x` there is `c > 0`
  (depending only on the angles and `x`) such that every closed facet walk with lengths `x` and
  `S(L) > 0` has a circumscribed facet polygon as above with
  `c ∑ᵢ (Q(x) zᵢ − B(x,z) xᵢ)² ≤ Q(x) ((S + |T| δ / 2)² − Q(z) Q(x))`.
  Hence `z` is close to the ray of `x` as soon as `Q(z) ≥ S(L) − f` with `f` small: the right side
  is then at most `Q(x) ((S + |T|δ/2)² − (S − f)(S + δ))`.
* `wulff_walk_circumscribed_near_rearrangement` (Hausdorff form): with `λ = B(x,z)/Q(x)` and
  `η = ∑ᵢ |zᵢ − λ xᵢ|`, there is `C > 0` depending only on `T` with
  `C η² ≤ (S + |T|δ/2)² − Q(z) Q(x)`, and `P_H` is within Hausdorff distance `η` (sup norm) of the
  translate `c + λ R(L)` (`wulff_poly_hull_lipschitz`).

**Assumptions.** Those of `wulff_walk_area_le` and `S(L) ≠ 0` (resp. `S(L) > 0`). For `S(L) = 0` the vertices
may lie on one line, `K` has empty interior and the half-plane polygon may be degenerate; the
nonvanishing is used only to find a point strictly inside every supporting half-plane.

**Not covered.** The hull area floor `2|K| ≥ S(L) − f(δ)` uniformly in the number of edges (step 1 of
the round-20 plan), hence neither the closeness of `K` to `P_H` nor the run-free hull stability.

**Proof sketch.** Let `c` be the mean of the vertices. Each `c × dᵢ < Hᵢ`: otherwise every vertex lies
on the line `u × dᵢ = Hᵢ`, every edge is parallel to `dᵢ`, and the shoelace sum is
`Hᵢ ⟨∑ edges, dᵢ⟩ = 0`. With the positive tensions `γᵢ = Hᵢ − c × dᵢ`, `wulff_tension_convexHull`
(`wulff_tension_convexHull`) gives a polygon whose vertex hull is `{p : p × dᵢ ≤ γᵢ}`; translating by
`c` gives `P_H`. Its support numbers equal `Hᵢ` because `K ⊆ P_H ⊆ {q × dᵢ ≤ Hᵢ}`. Since every edge
direction of `L` is a facet direction, `E_K(L) = E_{P_H}(L)`, which equals the facet energy
`∑ hᵢ xᵢ` of `P_H` (`wulff_halfplanes_eq_convexHull` and the helpers `wulff_walk_set_energy_eq`,
`wulff_walk_cryst_energy_facet`) and so `B(x, z)` (`wulffPolyEnergy_eq_mixed`). The area bound is
`wulff_polygon_volume_le` with monotonicity of the measure. For the stability form apply `wulff_polygon_minkowski_stability` with reference lengths `x`
to the list `(φᵢ, zᵢ, xᵢ)`, use symmetry of `B` on closed vectors and `wulff_walk_hull_energy_gap_facets` for
`S ≤ B ≤ S + |T| δ / 2`; the Hausdorff form adds Cauchy–Schwarz and `wulff_poly_hull_lipschitz` with first vertices
`λ v'` and `v'`, then translates by `c = w − λ v'`.

Catalogue: SF-09.

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffCircumscribedPolygon.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set

/-- **Circumscribed facet polygon of a walk.** Under the hypotheses of `wulff_walk_area_le` and `S(L) ≠ 0`, let
`K` be the convex hull of the vertices of `L`. There is a convex closed polygon on the facet angles of
`T` (entries `(φᵢ, xᵢ, zᵢ)`, `zᵢ ≥ 0`, positive area) whose vertex hull is the half-plane intersection
`{q : q × dᵢ ≤ h_K(φᵢ)}`, which contains `K`, has the support numbers `h_K(φᵢ)`, satisfies
`2|K| ≤ Q(z)` (Lebesgue measure) and `Q(z) = ∑_{i<j} zᵢzⱼ(dᵢ×dⱼ)`, and whose mixed form with the
walk's lengths is the energy of the walk against its own vertex hull: `B(x, z) = E_K(L)`. -/
theorem wulff_walk_circumscribed_facet_polygon (v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hS : wulffPolyShoelace v (wulffWalkEdges L) ≠ 0) :
    ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
      Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
      (∀ t ∈ Z, 0 ≤ t.2.2) ∧ wulffPolyYSum Z = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY Z) ∧
      convexHull ℝ {u | u ∈ wulffPolyVerts w Z} =
        {q | ∀ t ∈ T, wulffPolyCross q (wulffPolyDir t.1) ≤
          wulffSetSupport (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) t.1} ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts v L} ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w Z} ∧
      (∀ t ∈ T, wulffSetSupport (convexHull ℝ {u | u ∈ wulffPolyVerts w Z}) t.1 =
        wulffSetSupport (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) t.1) ∧
      2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ≤
        wulffPolyShoelace w (wulffPolyEdgesY Z) ∧
      wulffPolyShoelace w (wulffPolyEdgesY Z) = wulffPolyMixed (wulffPolyDiagY Z) ∧
      wulffPolyMixed Z = wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L := by
  sorry

/-- **Minkowski stability for the circumscribed facet polygon.** For admissible angles and lengths
`x` (the facet list `T`) there is `c > 0`, depending only on `T`, such that every closed facet walk
with lengths `x` (hypotheses of `wulff_walk_area_le`) and `S(L) > 0` has a circumscribed facet polygon
`(φᵢ, xᵢ, zᵢ)` as in `wulff_walk_circumscribed_facet_polygon` with
`c ∑ᵢ (Q(x) zᵢ − B(x,z) xᵢ)² ≤ Q(x) ((S + |T|(Q(x) − S)/2)² − Q(z) Q(x))`. -/
theorem wulff_walk_circumscribed_stability (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧ wulffPolyYSum Z = 0 ∧
        convexHull ℝ {u | u ∈ wulffWalkVerts v L} ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w Z} ∧
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ≤
          wulffPolyShoelace w (wulffPolyEdgesY Z) ∧
        wulffPolyMixed Z = wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ∧
        c * (Z.map fun t => (wulffPolyMixed (wulffPolyDiagX T) * t.2.2 -
            wulffPolyMixed Z * t.2.1) ^ 2).sum ≤
          wulffPolyMixed (wulffPolyDiagX T) *
            ((wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T)) := by
  sorry

/-- **The circumscribed facet polygon is Hausdorff-close to a dilate of the convex rearrangement.**
For admissible angles and lengths `x` there is `C > 0`, depending only on `T`, such that every closed
facet walk with lengths `x` and `S(L) > 0` has a circumscribed facet polygon `P_H` (lengths `zᵢ`, as in
`wulff_walk_circumscribed_facet_polygon`) for which, with `λ = B(x,z)/Q(x)` and `η = ∑ᵢ |zᵢ − λ xᵢ|`:
`C η² ≤ (S + |T|(Q(x) − S)/2)² − Q(z) Q(x)`, and `P_H` and `c + λ R(L)` are within Hausdorff
distance `η` (sup norm), where `R(L)` is the convex rearrangement started at any `v'` and
`c = w − λ v'`. -/
theorem wulff_walk_circumscribed_near_rearrangement (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧ wulffPolyYSum Z = 0 ∧
        convexHull ℝ {u | u ∈ wulffWalkVerts v L} ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w Z} ∧
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ≤
          wulffPolyShoelace w (wulffPolyEdgesY Z) ∧
        wulffPolyMixed Z = wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ∧
        ∀ lam η : ℝ, lam = wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) →
          η = (Z.map fun t => |t.2.2 - lam * t.2.1|).sum →
          C * η ^ 2 ≤
            (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T) ∧
          (∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z},
            ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
              ‖p - ((w - lam • v') + lam • q)‖ ≤ η) ∧
          (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
            ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z},
              ‖p - ((w - lam • v') + lam • q)‖ ≤ η) := by
  sorry

end Coelestis.Surface
