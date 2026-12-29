import CoelestisStatements.Surface.WulffCurveBoundary

/-!
# SF-09 · Equality case for curves: tangent statement and facet lengths

**Theory.** Planar crystalline Wulff construction (rounds 1–27). `W` is the convex Wulff polygon
(vertex hull of an admissible closed facet polygon `T` with first vertex `w`, positive area
`|W| = Q(y)/2`, positive support numbers, so `0 ∈ interior W`). Facet `i` has direction
`dᵢ = (cos φᵢ, sin φᵢ)`, length `yᵢ` and start vertex `wᵢ = w + ∑_{k<i} yₖdₖ`. For a closed curve
`γ` with absolutely continuous coordinates on `[0,1]`, `E_W(γ) = ∫₀¹ h_W(γ')`, `2A(γ) = ∫₀¹ γ × γ'`
and `λ = E_W(γ)/(2|W|)`. Round 27 (SF-09.18) proved: if `E_W(γ)² ≤ 2A(γ)·2|W|` (equality in the
Wulff inequality) and `2A(γ) > 0`, the convex hull of the curve is `c + λW` and the curve lies on
`c + λ∂W`.

**Results.**
* `wulff_curve_equality_support`: in the equality case, at almost every time the
  tangent line supports `c + λW` at `γ(τ)`, with `c + λW` on its left:
  `p × γ'(τ) ≤ γ(τ) × γ'(τ)` for all `p ∈ c + λW`. Path: `γ(τ) = c + λq(τ)`, `q(τ) ∈ W`, so
  `(γ − c) × γ' ≤ λ h_W(γ')` everywhere; the integrals agree (`∫ c × γ' = 0`, `2A = λE`), so equality
  holds a.e. (`wct_support_ae`).
* `wulff_curve_equality_tangent`, the tangent statement: with the same `c` and `λ`,
  (i) at a.e. time at which the curve is in the relative interior of facet `i` of `c + λW`
  (`yᵢ > 0`), `γ' = r dᵢ` with `r ≥ 0`; (ii) at a.e. time at which the curve is at a vertex,
  `γ' = 0`; (iii) for every facet, `∫ 1[γ(τ) ∈ relint facet i] ⟨γ'(τ), dᵢ⟩ dτ = λ yᵢ`: each facet is
  traversed exactly once in total, forward, with length `λ` times the edge length of `W`.
  Path: (i) from the support identity, testing `p` = the two end points of the facet and `p = 0`;
  (ii) the derivative vanishes a.e. on a level set (isolated points are countable,
  `deriv_zero_of_frequently_const`); (iii) upper bound `ℓᵢ ≤ λyᵢ` by pushing facet `i` of `W` in by
  `ε` (`Wε = W ∩ {p × dᵢ ≤ γᵢ − ε}`): SF-09.17 for `Wε` gives
  `(E − εℓᵢ)² ≥ E_{Wε}(γ)² ≥ 2A·2|Wε|` and the cut-off cap has area `≤ ε(yᵢ + 2Cε)` (the neighbouring
  facets bound it laterally, `wct_lateral`, `wct_cap`); letting `ε → 0` gives `Eℓᵢ ≤ 2A yᵢ`
  (`wct_perturb`). Lower bound: the curve lies on `∂(c + λW)`, every frontier point of `W` is a
  vertex or in the relative interior of a facet (`wct_frontier`), so `E ≤ ∑ γᵢℓᵢ ≤ λ∑γᵢyᵢ = E` and
  every inequality is an equality.
* `wulff_curve_equality_tangent_lipschitz`: the same for Lipschitz (in particular
  piecewise C¹) closed curves.

The test file records a counterexample to the boundary rate `O(D)` (round 28 target 2): rectangles
`2(1 + a) × 2(1 − a)` against the square have `D = 64a²` and a vertex at distance `≥ a` from every
translate of `λW`, so `wulff_general_walk_boundary_stable`'s `√D` cannot be replaced by `D`.

**Assumptions.** As SF-09.18: admissible `T`, `y ≥ 0`, positive area, positive support numbers;
`2A(γ) > 0` and `E_W(γ)² ≤ 2A(γ)·2|W|`.

**Not covered.** A monotone reparametrization (the statement is in terms of the a.e. derivative,
facet times and speeds, not of a homeomorphism onto `∂(c + λW)`); the rate of the boundary form
other than `√D` (`O(D)` is false, see the test; whether `O(D)` holds for the distance to the boundary
of the curve's own convex hull is open here); BV parametrizations; non-polygonal `W`; dimension
three.

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffCurveTangent.lean`.

Catalogue: SF-09.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology Pointwise

/-- **Tangent lines support `c + λW` in the equality case (`wulff_curve_equality_support`).** Setting of SF-09.18: a
closed curve with absolutely continuous coordinates on `[0,1]`, `2A(γ) > 0` and
`E_W(γ)² ≤ 2A(γ)·2|W|`. Besides the conclusions of SF-09.18 (`conv γ = c + λW`, the curve on
`c + λ∂W`, `λ = E_W(γ)/(2|W|)`), at almost every time the tangent line supports `c + λW` at `γ(τ)`
with `c + λW` on its left: `p × γ'(τ) ≤ γ(τ) × γ'(τ)` for every `p ∈ c + λW`. -/
theorem wulff_curve_equality_support (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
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
        convexHull ℝ (γ '' Icc (0 : ℝ) 1) = (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T})) ∧
        ∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 → ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          wulffPolyCross (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) (deriv γ τ) ≤ wulffPolyCross (γ τ) (deriv γ τ) := by
  sorry

/-- **Tangent statement in the equality case (`wulff_curve_equality_tangent`).** Setting of SF-09.18, with the same
translation `c` and `λ = E_W(γ)/(2|W|)`:
* at almost every time at which the curve is in the relative interior of the facet `i` of
  `c + λW` (start vertex `c + λwᵢ`, `wᵢ = w + ∑_{k<i} yₖdₖ`, direction `dᵢ`, `yᵢ > 0`), the derivative
  is a nonnegative multiple of `dᵢ`;
* at almost every time at which the curve is at a vertex `c + λv`, the derivative is zero;
* for every facet, the speed along `dᵢ` integrated over the times in its relative interior is
  `λ yᵢ`: each facet is traversed exactly once, in the positive direction, with total length `λ`
  times the edge length of `W`. -/
theorem wulff_curve_equality_tangent (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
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
        convexHull ℝ (γ '' Icc (0 : ℝ) 1) = (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T})) ∧
        (∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 → ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ)
          (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q → 0 < t.2.2 → ∀ s ∈ Ioo (0 : ℝ) 1,
          γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • (w + wulffPolyYSum P + (s * t.2.2) • wulffPolyDir t.1) →
          ∃ r : ℝ, 0 ≤ r ∧ deriv γ τ = r • wulffPolyDir t.1) ∧
        (∀ᵐ τ, ∀ v ∈ wulffPolyVerts w T, γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • v → deriv γ τ = 0) ∧
        ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q →
          ∫ τ in (0 : ℝ)..1, Set.indicator
            {τ | ∃ s ∈ Ioo (0 : ℝ) 1,
              γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • (w + wulffPolyYSum P + (s * t.2.2) • wulffPolyDir t.1)}
            (fun τ => (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1) τ =
            (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) * t.2.2 := by
  sorry

/-- **Tangent statement in the equality case for Lipschitz curves (`wulff_curve_equality_tangent_lipschitz`).** `wulff_curve_equality_tangent` for
closed curves Lipschitz on `[0,1]` (in particular piecewise C¹ closed curves). -/
theorem wulff_curve_equality_tangent_lipschitz (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) :
    ∀ (γ : ℝ → ℝ × ℝ) (Kγ : NNReal), LipschitzOnWith Kγ γ (Icc 0 1) → γ 0 = γ 1 →
      0 < wulffCurveArea2 γ →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 ≤
        wulffCurveArea2 γ * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) →
      ∃ c : ℝ × ℝ,
        convexHull ℝ (γ '' Icc (0 : ℝ) 1) = (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T})) ∧
        (∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 → ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ)
          (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q → 0 < t.2.2 → ∀ s ∈ Ioo (0 : ℝ) 1,
          γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • (w + wulffPolyYSum P + (s * t.2.2) • wulffPolyDir t.1) →
          ∃ r : ℝ, 0 ≤ r ∧ deriv γ τ = r • wulffPolyDir t.1) ∧
        (∀ᵐ τ, ∀ v ∈ wulffPolyVerts w T, γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • v → deriv γ τ = 0) ∧
        ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q →
          ∫ τ in (0 : ℝ)..1, Set.indicator
            {τ | ∃ s ∈ Ioo (0 : ℝ) 1,
              γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • (w + wulffPolyYSum P + (s * t.2.2) • wulffPolyDir t.1)}
            (fun τ => (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1) τ =
            (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) * t.2.2 := by
  sorry


/-! Proof-only definitions of the proof file, mirrored verbatim (landing 2026-12-28) so that both
trees declare the same definitions. No theorem statement uses them. -/

section ProofOnlyMirror

open Real
open Set MeasureTheory Filter Topology Pointwise

/-- Terms `f(wᵢ, tᵢ)` along the facet list, `wᵢ = w + ∑_{k<i} yₖdₖ` the start vertex of facet `i`. -/
noncomputable def wctTerms (f : ℝ × ℝ → ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ → List (ℝ × ℝ × ℝ) → List ℝ
  | _, [] => []
  | w, t :: T => f w t :: wctTerms f (w + t.2.2 • wulffPolyDir t.1) T

/-- Points strictly inside every facet half-plane. -/
def wctStrict (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∀ (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ), T = P ++ t :: Q →
    wulffPolyCross p (wulffPolyDir t.1) < wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1)}

/-- The linear map `p ↦ (⟨p, d(φ)⟩, p × d(φ))`, of determinant `−1`. -/
noncomputable def wctRot (φ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
  LinearMap.prod (Real.cos φ • LinearMap.fst ℝ ℝ ℝ + Real.sin φ • LinearMap.snd ℝ ℝ ℝ)
    (Real.sin φ • LinearMap.fst ℝ ℝ ℝ - Real.cos φ • LinearMap.snd ℝ ℝ ℝ)

/-- Times at which the curve is in the relative interior of the facet of `c + λW` with start
vertex `c + λa` and entry `t`. -/
def wctFacetTimes (γ : ℝ → ℝ × ℝ) (c : ℝ × ℝ) (lam : ℝ) (a : ℝ × ℝ) (t : ℝ × ℝ × ℝ) : Set ℝ :=
  {τ | ∃ s ∈ Ioo (0 : ℝ) 1, γ τ = c + lam • (a + (s * t.2.2) • wulffPolyDir t.1)}

/-- Speed along the facet direction, restricted to the facet times. -/
noncomputable def wctFacetSpeed (γ : ℝ → ℝ × ℝ) (c : ℝ × ℝ) (lam : ℝ) (a : ℝ × ℝ)
    (t : ℝ × ℝ × ℝ) (τ : ℝ) : ℝ :=
  (wctFacetTimes γ c lam a t).indicator
    (fun τ => (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1) τ

end ProofOnlyMirror

end Coelestis.Surface
