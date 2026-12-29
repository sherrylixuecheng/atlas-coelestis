import CoelestisStatements.Surface.WulffLevelStrips

/-!
# SF-09 · Wulff stability without side conditions, for walks with arbitrary edge directions and for curves

**Theory.** Planar crystalline Wulff construction (rounds 1–25). For a facet walk `L` with
per-direction lengths `x`, `S(L)` is its shoelace sum (twice the signed area), `Q(x)` that of its
convex rearrangement `R(L)` and `δ = Q(x) − S(L) ≥ 0` (`wulff_walk_area_le`). For a convex Wulff polygon `W` with
facet list `T` (lengths `y`), `2|W| = Q(y)`, `E_W` is the anisotropic energy `∑ ℓ h_W(n)` (walks) or
`∫ h_W(γ')` (curves) and `D = E_W² − 2A·2|W| ≥ 0` the Wulff deficit.

**Results.**
* `wulff_walk_hull_stable_sqrt`: run-free hull stability with rate `√δ` and a uniform
  constant, with no lower bound on `S(L)` and without round 23/25's side condition `Q(x) < 3S(L)`.
  For `δ ≤ σ/4` that condition holds automatically (`3S − Q = 2Q − 3δ ≥ 2σ − 3σ/4 > 0`) and the
  round-23 assembly runs (circumscribed polygon `wulff_walk_circumscribed_near_rearrangement_uniform`, hull floor `wulff_walk_hull_floor`, area gap `convex_hausdorff_of_area_gap`,
  energy gap `wulff_walk_hull_energy_gap_facets` for `λ = B/Q → 1`); for `δ > σ/4` both sets lie within `|T|·M` of their
  first vertices (diameter bound), and `|T|·M ≤ (|T|·M/√(σ/4))·√δ`.
* `wulff_general_walk_hull_stable`: stability for closed walks with **arbitrary** edge
  directions: the vertex hull is within `K₁ √D` of `c + λW`, `λ = E_W(L)/(2|W|)`. Each edge is
  replaced by its two facet edges in the cone of consecutive facet directions (round 3's facet
  reduction, here with vertex tracking `whq_facet_reduce`: the old vertices stay vertices, each new
  vertex is within `√(gain/κ)` of an old one, `gain` the shoelace increase, `κ` the least positive
  `dₐ × d_b`); then Minkowski (SF-09.6) and its stability (`wulff_polygon_minkowski_stability`) for the reduced lengths,
  `wulff_walk_hull_stable_sqrt` for the reduced walk, and `wulff_poly_hull_lipschitz` to pass from `R` to `λW`. Runs play no role.
* `wulff_curve_hull_stable`: closed curves with absolutely continuous coordinates
  (Lipschitz and piecewise C¹ curves included): for every `ε > 0` there are `c`, `λ` with the curve
  within `K₁ √D + ε` of `c + λW` and `c + λW` within `K₁ √D + ε` of the convex hull of the curve.
  Inscribed polygons (round 16's mesh estimate `wca_mesh`: `E_W(Pₙ) ≤ E_W(γ)`, `2A(Pₙ) → 2A(γ)`)
  give `D(Pₙ) ≤ D + o(1)`; `wulff_general_walk_hull_stable` for one fine `Pₙ` and uniform continuity of `γ` finish.
* `wulff_curve_hull_stable_lipschitz`: the same for Lipschitz closed curves.

**Assumptions.** Admissible angles `φs`, box `|xᵢ| ≤ M`, floor `Q(x) ≥ σ > 0`, `wulff_walk_area_le`
hypotheses. `wulff_general_walk_hull_stable`/`wulff_curve_hull_stable`/`wulff_curve_hull_stable_lipschitz`: `W` the vertex hull of an admissible closed facet polygon with
`y ≥ 0`, positive area and positive support numbers at the facet normals (`0 ∈ interior W`, used
for the box bound `xᵢ ≤ E₀/γ₀`); energy bound `E₀`, area floor `σ > 0` (`S(L) ≥ σ`, resp.
`2A(γ) > σ`). The floor cannot be dropped (round 19's degenerate walk, `S = Q = 0`).

**Not covered.** Closeness of the curve to the boundary `∂(c + λW)` (only the hull form and the
one-sided curve-to-`c + λW` bound); the equality case `D = 0` as an exact statement without `ε`
(needs a compactness step for `(c, λ)`); rectifiable (BV) parametrizations; non-polygonal `W`;
dimension three.

**Proof sketch.** See the results and `Coelestis/Surface/WulffCurveStability.lean`; constants are explicit there
(`K₀ = √(B₁/C) + (n+1)nM√(σ/4)/σ + 4Z₀√(2B₁/σ²) + nM/√(σ/4) + 1`, `B₁ = 2(nM)²n + n²σ`).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffCurveStability.lean`.

Catalogue: SF-09.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology Pointwise

/-- **Run-free Wulff hull stability with a square-root rate (`wulff_walk_hull_stable_sqrt`).** For admissible angles
`φs`, a box bound `M` and a floor `σ > 0` there is `K₀ > 0` such that for every facet list `T` on
`φs` with `|xᵢ| ≤ M` and `Q(x) ≥ σ` and every closed facet walk `L` with lengths `x` (hypotheses of
`wulff_walk_area_le`; no bound on the number of edges or runs, no lower bound on `S(L)`, no condition
`Q(x) < 3S(L)`), the vertex hull `K` of `L` and a translate `c + R(L)` of its convex rearrangement
(started at any `v'`) are within Hausdorff distance `K₀ √(Q(x) − S(L))` (sup norm). -/
theorem wulff_walk_hull_stable_sqrt (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      ∃ c : ℝ × ℝ,
        (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
          ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
            ‖k - (c + q)‖ ≤ K₀ * Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) -
              wulffPolyShoelace v (wulffWalkEdges L))) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
          ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ‖k - (c + q)‖ ≤ K₀ * Real.sqrt (wulffPolyMixed (wulffPolyDiagX T) -
              wulffPolyShoelace v (wulffWalkEdges L))) := by
  sorry

/-- **Wulff stability for closed walks with arbitrary edge directions (`wulff_general_walk_hull_stable`).** Let `W` be the
vertex hull of an admissible closed facet polygon `T` with positive area `|W| = Q(y)/2` and positive
support numbers at the facet normals (`0 ∈ interior W`). For every energy bound `E₀` and area floor
`σ > 0` there is `K₁ > 0` such that every closed walk `L` (any edge directions, `ℓ ≥ 0`) with
`E_W(L) ≤ E₀` and `S(L) = 2A(L) ≥ σ` has, for `λ = E_W(L)/(2|W|)` and some translation `c`, its
vertex hull `K` and `c + λW` within Hausdorff distance `K₁ √D` (sup norm), where
`D = E_W(L)² − S(L)·2|W| ≥ 0` is the Wulff deficit. -/
theorem wulff_general_walk_hull_stable (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      wulffWalkSum L = 0 → wulffWalkCrystEnergy w T L ≤ E₀ →
      σ ≤ wulffPolyShoelace v (wulffWalkEdges L) →
      ∃ c : ℝ × ℝ,
        (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
          ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
            ‖k - (c + (wulffWalkCrystEnergy w T L /
                wulffPolyShoelace w (wulffPolyEdgesY T)) • q)‖ ≤
              K₁ * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
                wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T))) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ‖k - (c + (wulffWalkCrystEnergy w T L /
                wulffPolyShoelace w (wulffPolyEdgesY T)) • q)‖ ≤
              K₁ * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
                wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T))) := by
  sorry

/-- **Wulff stability for closed curves against a polygonal Wulff shape (`wulff_curve_hull_stable`).** Let `W` be the
vertex hull of an admissible closed facet polygon `T` with positive area and positive support
numbers at the facet normals (`0 ∈ interior W`). For every energy bound `E₀` and area floor `σ > 0`
there is `K₁ > 0` such that every closed curve `γ` with absolutely continuous coordinates on
`[0,1]` (in particular every Lipschitz or piecewise C¹ closed curve), `E_W(γ) ≤ E₀` and
`2A(γ) > σ`, and every `ε > 0`, have a translation `c` and a factor `λ` with: every point of
`γ([0,1])` within `K₁ √D + ε` of `c + λW`, and every point of `c + λW` within `K₁ √D + ε` of the
convex hull of `γ([0,1])` (sup norm), where `D = E_W(γ)² − 2A(γ)·2|W|` is the Wulff deficit. So the
Hausdorff distance from the convex hull of the curve to the family of translates and dilates of `W`
is at most `K₁ √D`. -/
theorem wulff_curve_hull_stable (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ γ : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 → γ 0 = γ 1 →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤ E₀ →
      σ < wulffCurveArea2 γ →
      ∀ ε > 0, ∃ (c : ℝ × ℝ) (lam : ℝ),
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ‖γ s - (c + lam • q)‖ ≤
            K₁ * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ (γ '' Icc (0 : ℝ) 1),
            ‖k - (c + lam • q)‖ ≤
              K₁ * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
                wulffCurveArea2 γ *
                  (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) := by
  sorry

/-- **Wulff stability for closed Lipschitz curves (`wulff_curve_hull_stable_lipschitz`).** `wulff_curve_hull_stable` for closed curves that are
Lipschitz on `[0,1]` (via `wca_absCont_of_lipschitz`). -/
theorem wulff_curve_hull_stable_lipschitz (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (γ : ℝ → ℝ × ℝ) (K : NNReal), LipschitzOnWith K γ (Icc 0 1) →
      γ 0 = γ 1 →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤ E₀ →
      σ < wulffCurveArea2 γ →
      ∀ ε > 0, ∃ (c : ℝ × ℝ) (lam : ℝ),
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ‖γ s - (c + lam • q)‖ ≤
            K₁ * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ (γ '' Icc (0 : ℝ) 1),
            ‖k - (c + lam • q)‖ ≤
              K₁ * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
                wulffCurveArea2 γ *
                  (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) := by
  sorry

end Coelestis.Surface
