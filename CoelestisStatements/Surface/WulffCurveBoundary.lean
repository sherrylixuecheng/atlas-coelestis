import CoelestisStatements.Surface.WulffCurveStability

/-!
# SF-09 · Wulff stability for curves: explicit dilation, boundary form, exact equality case

**Theory.** Planar crystalline Wulff construction (rounds 1–26). `W` is the convex Wulff polygon
(vertex hull of an admissible closed facet polygon `T`, positive area `|W| = Q(y)/2`, positive
support numbers at the facet normals, so `0 ∈ interior W`). For a closed walk or curve `E_W` is the
anisotropic energy, `2A` twice the signed area, `D = E_W² − 2A·2|W| ≥ 0` the Wulff deficit and
`λ = E_W/(2|W|)`.

**Results.**
* `wulff_general_walk_boundary_stable`: for closed walks with arbitrary edge directions
  (setting of `wulff_general_walk_hull_stable`), besides the Hausdorff closeness of the vertex hull to `c + λW`, every vertex
  is within `K₂ √D` of a point `c + λq` with `q ∈ ∂W`. Path: `wulff_general_walk_hull_stable` gives `c`; the facet reduction
  `L'` of `L` (round 26, vertices of `L` stay vertices) has rearrangement deficit
  `δ' ≤ D/2|W|` (Minkowski SF-09.1); `wulff_walk_runfree_vertex_slack` at a vertex `u` with `η = √(D/2|W|) + θ/8` either puts
  every vertex of `L'` within `η` of `u`, or gives `b` with `(x − u) × b ≤ 3η‖b‖` on the hull of `L'`;
  via the hull closeness this is a supporting-line bound for `c + λW` near `u`, and a segment from
  `c + λq₀` in the normal direction leaves `c + λW` and crosses `c + λ∂W` (`wcb_frontier_near`);
  compactness of `∂W` removes `θ`.
* `wulff_curve_boundary_stable_eps`: closed curves with absolutely continuous
  coordinates, with the explicit factor `λ = E_W(γ)/(2|W|)`: within `K √D + ε`, the curve is near
  `c + λW` and near `c + λ∂W`, and `c + λW` is near the convex hull of the curve. Path as in
  `wulff_curve_hull_stable` with `wulff_general_walk_boundary_stable` for one fine inscribed polygon `Pₙ`; the dilation changes by
  `(E_W(γ) − E_W(Pₙ))/2|W| ≤ (√D + √τ)/2|W|`, since `0 ≤ E_W(Pₙ) ≤ E_W(γ)`,
  `E_W(Pₙ)² ≥ 2A(Pₙ)·2|W|` (Wulff for walks) and `2A(Pₙ) → 2A(γ)`.
* `wulff_curve_boundary_stable`: the same with no `ε`. The translations `c_m` for
  `ε = 1/(m+1)` are bounded; a convergent subsequence and compactness of `W`, `∂W` and of the convex
  hull of the curve (`wcb_hull_compact`, Carathéodory) give the bounds `K √D` exactly.
* `wulff_curve_equality` (SF-09.18): equality case. If `E_W(γ)² ≤ 2A(γ)·2|W|` (so `D = 0`) and
  `2A(γ) > 0`, the convex hull of `γ([0,1])` equals `c + λW` and the whole curve lies on
  `c + λ∂W = ∂(c + λW)`.
* `wulff_curve_boundary_stable_lipschitz`, `wulff_curve_equality_lipschitz` (`wulff_curve_boundary_stable_lipschitz`, `wulff_curve_equality_lipschitz`):
  the same for closed Lipschitz (in particular piecewise C¹) curves.

**Assumptions.** As `wulff_general_walk_hull_stable`/`wulff_curve_hull_stable`: admissible `T`, `y ≥ 0`, positive area, positive support numbers;
energy bound `E₀` and area floor `σ > 0` (`S(L) ≥ σ`, resp. `2A(γ) > σ`) for the stability results,
`2A(γ) > 0` for the equality case. Sup norm on `ℝ × ℝ`.

**Not covered.** The tangent statement (a.e. `γ'` a nonnegative multiple of an edge direction of
`W` in the equality case); a rate better than `√D` for the boundary form (the expected rate is
`O(D)`); rectifiable (BV) parametrizations; non-polygonal `W`; dimension three; dropping
`0 ∈ interior W`.

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffCurveBoundary.lean`.

Catalogue: SF-09.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology Pointwise

/-- **Wulff stability for closed walks in boundary form (`wulff_general_walk_boundary_stable`).** Setting of `wulff_general_walk_hull_stable`. There is
`K₂ > 0` such that every closed walk `L` (any edge directions, `ℓ ≥ 0`) with `E_W(L) ≤ E₀` and
`S(L) ≥ σ` has, for `λ = E_W(L)/(2|W|)` and some `c`, its vertex hull `K` and `c + λW` within
Hausdorff distance `K₂ √D`, and moreover every vertex of `L` within `K₂ √D` of a point `c + λq`
with `q` on the frontier of `W` (so within `K₂ √D` of `∂(c + λW)`), `D = E_W(L)² − S(L)·2|W|`
(sup norm). -/
theorem wulff_general_walk_boundary_stable (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      wulffWalkSum L = 0 → wulffWalkCrystEnergy w T L ≤ E₀ →
      σ ≤ wulffPolyShoelace v (wulffWalkEdges L) →
      ∃ c : ℝ × ℝ,
        (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
          ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
            ‖k - (c + (wulffWalkCrystEnergy w T L /
                wulffPolyShoelace w (wulffPolyEdgesY T)) • q)‖ ≤
              K₂ * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
                wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T))) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ‖k - (c + (wulffWalkCrystEnergy w T L /
                wulffPolyShoelace w (wulffPolyEdgesY T)) • q)‖ ≤
              K₂ * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
                wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T))) ∧
        (∀ u ∈ wulffWalkVerts v L,
          ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}),
            ‖u - (c + (wulffWalkCrystEnergy w T L /
                wulffPolyShoelace w (wulffPolyEdgesY T)) • q)‖ ≤
              K₂ * Real.sqrt (wulffWalkCrystEnergy w T L ^ 2 -
                wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace w (wulffPolyEdgesY T))) := by
  sorry

/-- **Wulff stability for closed curves with explicit dilation, boundary form included, up to
`ε` (`wulff_curve_boundary_stable_eps`).** Setting of `wulff_curve_hull_stable`. There is `K > 0` such that for every closed curve `γ` with
absolutely continuous coordinates on `[0,1]`, `E_W(γ) ≤ E₀`, `2A(γ) > σ`, and every `ε > 0`, with
the explicit factor `λ = E_W(γ)/(2|W|)` and some translation `c`: every point of `γ([0,1])` is within
`K √D + ε` of `c + λW` and of a point `c + λq`, `q ∈ ∂W`, and every point of `c + λW` is within
`K √D + ε` of the convex hull of the curve, `D = E_W(γ)² − 2A(γ)·2|W|` (sup norm). -/
theorem wulff_curve_boundary_stable_eps (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ γ : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 → γ 0 = γ 1 →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤ E₀ →
      σ < wulffCurveArea2 γ →
      ∀ ε > 0, ∃ c : ℝ × ℝ,
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ (γ '' Icc (0 : ℝ) 1),
            ‖k - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}),
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) + ε) := by
  sorry

/-- **Wulff stability for closed curves, exact form (`wulff_curve_boundary_stable`).** `wulff_curve_boundary_stable_eps` without `ε`: there is
`K > 0` such that every closed curve `γ` with absolutely continuous coordinates on `[0,1]`,
`E_W(γ) ≤ E₀` and `2A(γ) > σ` has a translation `c` with, for `λ = E_W(γ)/(2|W|)`: every point of
`γ([0,1])` within `K √D` of `c + λW`, every point of `c + λW` within `K √D` of the convex hull of the
curve, and every point of `γ([0,1])` within `K √D` of `c + λ ∂W = ∂(c + λW)`,
`D = E_W(γ)² − 2A(γ)·2|W|` (sup norm). Compactness of the translations removes `ε`. -/
theorem wulff_curve_boundary_stable (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ γ : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 → γ 0 = γ 1 →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤ E₀ →
      σ < wulffCurveArea2 γ →
      ∃ c : ℝ × ℝ,
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ (γ '' Icc (0 : ℝ) 1),
            ‖k - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}),
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) := by
  sorry

/-- **Equality case of the Wulff inequality for closed curves (SF-09.18).** Setting of `wulff_general_walk_hull_stable`.
If a closed curve `γ` with absolutely continuous coordinates on `[0,1]` and `2A(γ) > 0` attains
equality in the Wulff inequality, `E_W(γ)² ≤ 2A(γ)·2|W|` (the reverse inequality always holds), then
for `λ = E_W(γ)/(2|W|)` and some `c` the convex hull of `γ([0,1])` is exactly `c + λW` and every
point of the curve lies on `c + λ ∂W = ∂(c + λW)`. -/
theorem wulff_curve_equality (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) :
    ∀ γ : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 → γ 0 = γ 1 →
      0 < wulffCurveArea2 γ →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 ≤
        wulffCurveArea2 γ * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) →
      ∃ c : ℝ × ℝ,
        convexHull ℝ (γ '' Icc (0 : ℝ) 1) =
            (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) ''
              (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          γ s ∈ (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) ''
              frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) := by
  sorry

/-- **Wulff stability for closed Lipschitz curves, exact form (`wulff_curve_boundary_stable_lipschitz`).** `wulff_curve_boundary_stable` for closed
curves Lipschitz on `[0,1]` (in particular piecewise C¹ closed curves). -/
theorem wulff_curve_boundary_stable_lipschitz (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (E₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (γ : ℝ → ℝ × ℝ) (Kγ : NNReal), LipschitzOnWith Kγ γ (Icc 0 1) →
      γ 0 = γ 1 →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤ E₀ →
      σ < wulffCurveArea2 γ →
      ∃ c : ℝ × ℝ,
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) ∧
        (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          ∃ k ∈ convexHull ℝ (γ '' Icc (0 : ℝ) 1),
            ‖k - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}),
          ‖γ s - (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q)‖ ≤
            K * Real.sqrt (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 -
              wulffCurveArea2 γ *
                (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal))) := by
  sorry

/-- **Equality case for closed Lipschitz curves (`wulff_curve_equality_lipschitz`).** SF-09.18 for closed curves Lipschitz
on `[0,1]`. -/
theorem wulff_curve_equality_lipschitz (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) :
    ∀ (γ : ℝ → ℝ × ℝ) (Kγ : NNReal), LipschitzOnWith Kγ γ (Icc 0 1) → γ 0 = γ 1 →
      0 < wulffCurveArea2 γ →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 ≤
        wulffCurveArea2 γ * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) →
      ∃ c : ℝ × ℝ,
        convexHull ℝ (γ '' Icc (0 : ℝ) 1) =
            (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) ''
              (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          γ s ∈ (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) ''
              frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) := by
  sorry

end Coelestis.Surface
