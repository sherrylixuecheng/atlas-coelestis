import CoelestisStatements.Surface.WulffCircumscribedPolygon

/-!
# SF-09 · Uniform Minkowski constants and the area-gap lemma for nested convex sets

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffCircumscribedPolygon`: an
admissible facet angle list `φs`, closed length vectors on it, `Q(x) = B(x,x)` and the mixed form
`B(x,y) = ∑_{i<j} xᵢ yⱼ (dᵢ × dⱼ)`. For a closed facet walk `L` with per-direction lengths `x`,
`S = S(L)` its shoelace sum, `δ = Q(x) − S`, `K` its vertex hull and `P_H` (lengths `z`) the
circumscribed facet polygon of `wulff_walk_circumscribed_facet_polygon`.

**Results.**
* `wulff_polygon_minkowski_stability_uniform`: the constant of `wulff_polygon_minkowski_stability` can be chosen uniformly
  over all reference vectors `y` on the angles `φs` with `|yᵢ| ≤ M` and `Q(y) ≥ σ > 0`.
* `wulff_walk_circumscribed_stability_uniform`: the constant of `wulff_walk_circumscribed_stability` is uniform over all facet
  lists `T` on the angles `φs` with `|xᵢ| ≤ M` and `Q(x) ≥ σ > 0`.
* `wulff_walk_circumscribed_near_rearrangement_uniform`: the same for `wulff_walk_circumscribed_near_rearrangement`.
* `convex_hausdorff_of_area_gap`: for compact convex `K` inside a convex `P` of diameter `≤ D`
  (sup norm) with `|K| > 0`, every point of `P` is within `2D √((|P| − |K|)/|K|)` of `K`. Together
  with `K ⊆ P` this is a Hausdorff bound from the area gap and the area floor `|K|`.
* `wulff_walk_hull_stable_of_area_floor` (conditional assembly): if a facet walk with `S > 0`
  satisfies a hull area floor `S − f ≤ 2|K|` with `S − f > 0`, then `K` and the translate
  `(w − λ v') + λ R(L)` of a dilate of its convex rearrangement are within Hausdorff distance
  `η + 4 (∑ zᵢ) √((Q(z) − (S − f))/(S − f))` (sup norm), with `C η² ≤ (S + |T|δ/2)² − (S − f) Q(x)`
  and `Q(z) Q(x) ≤ (S + |T|δ/2)²`. The floor is an explicit hypothesis: it is the one input of the
  run-free hull stability not proved here.

**Assumptions.** Admissible angles; the box `|xᵢ| ≤ M` and the floor `Q(x) ≥ σ > 0` for the uniform
constants (a compact family of reference vectors); for the area-gap lemma `K` compact and convex,
`P` convex, `K ⊆ P`, a diameter bound `D` for `P` and `|K| > 0`.

**Not covered.** The hull area floor `2|K| ≥ S(L) − f(δ)` uniformly in the number of edges (round-20
step 1). Numerically (round 22, scratch scripts) `S − 2|K| ≤ δ/2` holds on every walk tested and is
attained by twice-traversed convex polygons; a proof needs winding numbers (it follows from the
crystalline form `Q(x) ≥ 2 ∫ w²` of an isoperimetric inequality for the winding-number function
`w` of the walk, which is not formalized). Hence the run-free hull stability is still open.

**Proof sketch.** Uniform constant: on the compact set of pairs `(y, z)` with `y` in the box,
`y` closed, `Q(y) ≥ σ`, `z` supported on the indices of `φs`, closed, `B(z, y) = 0`, `∑ zᵢ² = 1`,
the continuous function `Q(z)` attains its maximum, which is negative by `wulff_polygon_minkowski_stability` at that `y`
(`wms_core`); normalisation and the algebra of `wulff_polygon_minkowski_stability` give the inequality. `wulff_walk_circumscribed_stability`/`wulff_walk_circumscribed_near_rearrangement` are then
rerun with this constant (`C = c σ / (|φs| + 1)` for .56). Area gap: if `p ∈ P` is farther than `r`
from `K`, separate `p` from the closed convex set `K + B(0, r)` by a linear functional `f`
(Hahn–Banach); with `m = |f(1,0)| + |f(0,1)|`, `f ≤ u − r m` on `K` and `f(p) > u`, while
`f(p) − f(k) ≤ m D`. The homothetic copy of `K` with centre `p` and ratio `t = r/(2D)` lies in `P`
(convexity) and in `{f > u − r m/2}`, so it is disjoint from `K`; its area is `t² |K|`, hence
`|K| + t² |K| ≤ |P|`. The point-distance bound follows by taking `r` between the bound and the
distance from `p` to `K` (attained, `K` compact).
The assembly combines `wulff_walk_circumscribed_near_rearrangement`, the area-gap lemma for `K ⊆ P_H` (diameter of `P_H` at most
`2 ∑ zᵢ`, from `wulff_poly_hull_lipschitz` with `λ = 0`; `|P_H| = Q(z)/2` by `wulff_polygon_volume_eq`) and the floor.

Catalogue: SF-09.

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffHullAreaGap.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory

/-- **Quantitative Minkowski inequality with a uniform constant.** For admissible angles `φs`, a
box bound `M` and an area floor `σ > 0` there is `c > 0` such that every closed reference vector `y`
on `φs` with `|yᵢ| ≤ M` and `Q(y) ≥ σ` and every closed `x` on the same angles satisfy
`c ∑ᵢ (Q(y) xᵢ − B(x,y) yᵢ)² ≤ Q(y) (B(x,y)² − Q(x) Q(y))` (`wulff_polygon_minkowski_stability` with `c` independent of `y`). -/
theorem wulff_polygon_minkowski_stability_uniform (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.2| ≤ M) →
      wulffPolyYSum T = 0 → σ ≤ wulffPolyMixed (wulffPolyDiagY T) →
      ∀ T' : List (ℝ × ℝ × ℝ),
        T'.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) →
        wulffPolyXSum T' = 0 →
        c * (T'.map fun t => (wulffPolyMixed (wulffPolyDiagY T) * t.2.1 -
            wulffPolyMixed T' * t.2.2) ^ 2).sum ≤
          wulffPolyMixed (wulffPolyDiagY T) *
            (wulffPolyMixed T' ^ 2 - wulffPolyMixed (wulffPolyDiagX T') *
              wulffPolyMixed (wulffPolyDiagY T)) := by
  sorry

/-- **`wulff_walk_circumscribed_stability` with a uniform constant.** For admissible angles `φs`, a box bound `M` and a floor
`σ > 0` there is `c > 0` such that for every facet list `T` on `φs` with `|xᵢ| ≤ M` and
`Q(x) ≥ σ`, every closed facet walk with lengths `x` and `S(L) > 0` has a circumscribed facet
polygon (`wulff_walk_circumscribed_facet_polygon`) with `c ∑ᵢ (Q(x) zᵢ − B(x,z) xᵢ)² ≤ Q(x) ((S + |T| δ/2)² − Q(z) Q(x))`. -/
theorem wulff_walk_circumscribed_stability_uniform (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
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

/-- **`wulff_walk_circumscribed_near_rearrangement` with a uniform constant.** For admissible angles `φs`, a box bound `M` and a floor
`σ > 0` there is `C > 0` such that for every facet list `T` on `φs` with `|xᵢ| ≤ M` and
`Q(x) ≥ σ`, every closed facet walk with lengths `x` and `S(L) > 0` has a circumscribed facet
polygon `P_H` (lengths `z`) with, for `λ = B(x,z)/Q(x)` and `η = ∑ᵢ |zᵢ − λ xᵢ|`,
`C η² ≤ (S + |T|δ/2)² − Q(z) Q(x)`, and `P_H` and `(w − λ v') + λ R(L)` within Hausdorff distance
`η` (sup norm). -/
theorem wulff_walk_circumscribed_near_rearrangement_uniform (φs : List ℝ)
    (hA : WulffPolyAngles φs) (M σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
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

/-- **Area gap and area floor give Hausdorff closeness (nested convex sets, sup norm).** Let
`K ⊆ P ⊆ ℝ²` with `K` compact and convex, `P` convex with diameter at most `D` and `|K| > 0`
(Lebesgue measure). Every point of `P` lies within `2D √((|P| − |K|)/|K|)` of `K`. -/
theorem convex_hausdorff_of_area_gap (K P : Set (ℝ × ℝ)) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hP : Convex ℝ P) (hKP : K ⊆ P) (D : ℝ) (hD : ∀ p ∈ P, ∀ q ∈ P, ‖p - q‖ ≤ D)
    (hpos : 0 < (volume K).toReal) :
    ∀ p ∈ P, ∃ k ∈ K, ‖p - k‖ ≤
      2 * D * Real.sqrt (((volume P).toReal - (volume K).toReal) / (volume K).toReal) := by
  sorry

/-- **Run-free hull stability, conditional on the hull area floor.** For admissible `T` there is
`C > 0` (depending only on `T`) such that every closed facet walk with lengths `x` (hypotheses of
`wulff_walk_area_le`), `S(L) > 0`, and an area floor `S − f ≤ 2|K|` with `S − f > 0` (`K` the vertex hull) has a
circumscribed facet polygon `P_H` (lengths `zᵢ ≥ 0`, `wulff_walk_circumscribed_facet_polygon`) with `Q(z) Q(x) ≤ (S + |T|δ/2)²`, and
for `λ = B(x,z)/Q(x)`, `η = ∑ᵢ |zᵢ − λ xᵢ|`: `C η² ≤ (S + |T|δ/2)² − (S − f) Q(x)`; every point of
`K` is within `η` of `(w − λ v') + λ R(L)`, and every point of `(w − λ v') + λ R(L)` is within
`η + 4 (∑ zᵢ) √((Q(z) − (S − f))/(S − f))` of `K` (sup norm). The floor is the only input not
proved here (round-20 step 1). -/
theorem wulff_walk_hull_stable_of_area_floor (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)) (f : ℝ), (∀ e ∈ L, 0 ≤ e.2) →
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

end Coelestis.Surface
