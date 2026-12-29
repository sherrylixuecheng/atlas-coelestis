import CoelestisStatements.Surface.WulffCurve
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# SF-09 · Sharpness of the curve Wulff inequality: the Wulff polygon as a closed C¹ curve

**Theory.** Planar Wulff construction. SF-09.15 (`wulff_curve_energy_sq`) gives
`E_W(γ)² ≥ 4 |W| A(γ)` for every closed C¹ curve `γ` and bounded `W` with `0 ∈ interior W`. This
module shows that the bound is attained by the boundary of `W` itself when `W` is a convex polygon,
so it is the minimum of the Wulff energy among closed C¹ curves of prescribed signed area.

**Setting.** `W = convexHull {vertices}` of an admissible convex closed polygon (rounds 6–12):
facet angles `T.map Prod.fst` admissible (`WulffPolyAngles`), lengths `yᵢ ≥ 0`, `∑ yᵢ dᵢ = 0`,
positive shoelace sum. Edge vectors `eⱼ = yⱼ dⱼ` (`wulffPolyEdgesY T`), first vertex `w`,
`m = |T|` edges, vertex `pⱼ = w + e₀ + ⋯ + eⱼ₋₁`.

**Curve.** Speed profile: `ρ(u) = 6 max(0, u − u²)` (`wulffBump`), `σ(u) = ∫₀ᵘ ρ`
(`wulffStep`; `σ = 0` on `(−∞, 0]`, `σ = 1` on `[1, ∞)`). The curve is
`γ(t) = w + ∑ⱼ σ(mt − j) eⱼ` (`wulffPolyCurve`), with velocity `γ'(t) = ∑ⱼ m ρ(mt − j) eⱼ`
(`wulffPolyCurveVel`), defined and continuous on all of `ℝ`. On `[j/m, (j+1)/m]` it runs along
edge `j` from `pⱼ` to `pⱼ₊₁` (`wpc_trace`), counterclockwise, with velocity vanishing at the
vertices, so `γ'` is continuous.

**Results.**
* `wulff_curve_polygon_eq` (unnumbered): `γ` satisfies every hypothesis of SF-09.15
  (continuous on `[0,1]`, `HasDerivAt γ (γ' t) t` on `(0,1)`, `γ'` continuous on `[0,1]`,
  `γ 0 = γ 1`), `2A(γ) = 2|W|`, `E_W(γ) = 2|W|`, hence `(2A(γ))(2|W|) = E_W(γ)²`, i.e.
  `E_W(γ)² = 4 |W| A(γ)` with `A(γ) = |W|` (Lebesgue measure).
* `wulff_curve_polygon_isLeast` (proposed SF-09.16): with also `0 ∈ interior W`, for every
  `k ≥ 0` the least Wulff energy of a closed C¹ curve with `2A(γ) = k² · 2|W|` is `k · 2|W|`,
  attained by the scaled Wulff curve `t ↦ k γ(t)`.

**Assumptions.** Exactly the polygon hypotheses above; `0 ∈ interior W` only for the minimality
statement (it is the hypothesis of SF-09.15). No new reference.

**Not covered.** Non-polygonal `W` (curved Wulff shapes); uniqueness of minimizers among curves
(equality case of SF-09.15); non-C¹ curves; dimension three.

**Proof sketch.** At each time at most one edge is active (`wpc_active`), and while edge `i` is
active `γ(t) = pᵢ + σ(mt − i) eᵢ` (`wpc_split`). Hence pointwise
`γ × γ' = ∑ⱼ m ρ(mt − j) (pⱼ × eⱼ)`, and `h_W(γ') = ` the same sum because
`h_W(c eⱼ) = c (pⱼ × eⱼ)` for `c ≥ 0` (support number of facet `j`: `wulff_support_fn_facet`,
`wulff_support_fn_eq_sSup`, `wulff_halfplanes_eq_convexHull`). That sum is the derivative of
`∑ⱼ σ(mt − j)(pⱼ × eⱼ)`, so both integrals equal `∑ⱼ pⱼ × eⱼ`, the shoelace sum, which is
`2|W|` by `wulff_polygon_volume_eq` (`wulff_polygon_volume_eq`). Scaling by `k` multiplies `2A` by `k²` and `E_W`
by `k`; the lower bound is SF-09.15 with `E_W ≥ 0` (`0 ∈ W`).

Catalogue: SF-09 (unnumbered `wulff_curve_polygon_eq`, SF-09.16; helpers unnumbered).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffCurveSharp.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Pointwise

/-- Bump `ρ(u) = 6 · max(0, u − u²)`: continuous, nonnegative, zero outside `(0, 1)`. -/
noncomputable def wulffBump (u : ℝ) : ℝ := 6 * max 0 (u - u ^ 2)

/-- Step `σ(u) = ∫₀ᵘ ρ`: `σ = 0` on `(−∞, 0]`, `σ = 1` on `[1, ∞)`, `σ' = ρ`. -/
noncomputable def wulffStep (u : ℝ) : ℝ := ∫ x in (0 : ℝ)..u, wulffBump x

/-- Curve through the polygon with first vertex `v` and edge vectors `E` (`m` edges): on
`[j/m, (j+1)/m]` it runs along edge `j` as `p_j + σ(mt − j) e_j`. -/
noncomputable def wulffPolyCurve (v : ℝ × ℝ) (E : List (ℝ × ℝ)) (t : ℝ) : ℝ × ℝ :=
  v + ∑ j ∈ Finset.range E.length, wulffStep (E.length * t - j) • E.getD j 0

/-- Velocity of `wulffPolyCurve`: `∑ⱼ m ρ(mt − j) eⱼ`. -/
noncomputable def wulffPolyCurveVel (E : List (ℝ × ℝ)) (t : ℝ) : ℝ × ℝ :=
  ∑ j ∈ Finset.range E.length, (wulffBump (E.length * t - j) * E.length) • E.getD j 0

/-- **Attainment of the curve Wulff inequality by the Wulff polygon (SF-09, unnumbered `wulff_curve_polygon_eq`).**
For an admissible convex closed polygon with first vertex `w`, edge list `T` (`yᵢ ≥ 0`, closed,
positive shoelace sum) and `W` the convex hull of its vertices, the curve
`γ = wulffPolyCurve w (wulffPolyEdgesY T)` tracing `∂W` counterclockwise is a closed C¹ curve in
the sense of SF-09.15 (velocity `wulffPolyCurveVel`), `2A(γ) = 2|W|`, `E_W(γ) = 2|W|`, and
`(2A(γ)) · (2|W|) = E_W(γ)²`: equality in `E_W(γ)² ≥ 4|W|A(γ)`. -/
theorem wulff_curve_polygon_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T)) :
    ContinuousOn (wulffPolyCurve w (wulffPolyEdgesY T)) (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (wulffPolyCurve w (wulffPolyEdgesY T))
        (wulffPolyCurveVel (wulffPolyEdgesY T) t) t) ∧
      ContinuousOn (wulffPolyCurveVel (wulffPolyEdgesY T)) (Icc 0 1) ∧
      wulffPolyCurve w (wulffPolyEdgesY T) 0 = wulffPolyCurve w (wulffPolyEdgesY T) 1 ∧
      wulffCurveArea2 (wulffPolyCurve w (wulffPolyEdgesY T)) =
        2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal ∧
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T})
          (wulffPolyCurve w (wulffPolyEdgesY T)) =
        2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal ∧
      wulffCurveArea2 (wulffPolyCurve w (wulffPolyEdgesY T)) *
          (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) =
        wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T})
          (wulffPolyCurve w (wulffPolyEdgesY T)) ^ 2 := by
  sorry

/-- **Minimum of the Wulff energy among closed C¹ curves of prescribed area (SF-09, proposed
SF-09.16).** For the polygonal Wulff shape `W` of `wulff_curve_polygon_eq` with `0 ∈ interior W` and
`k ≥ 0`, the set of Wulff energies `E_W(γ)` of closed C¹ curves `γ` (in the sense of SF-09.15) with
`2A(γ) = k² · 2|W|` has least element `k · 2|W|`; it is attained by `t ↦ k γ_W(t)`. -/
theorem wulff_curve_polygon_isLeast (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (h0 : (0 : ℝ × ℝ) ∈ interior (convexHull ℝ {u | u ∈ wulffPolyVerts w T})) (k : ℝ)
    (hk : 0 ≤ k) :
    IsLeast {E : ℝ | ∃ γ γ' : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t) ∧ ContinuousOn γ' (Icc 0 1) ∧
        γ 0 = γ 1 ∧
        wulffCurveArea2 γ =
          k ^ 2 * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) ∧
        E = wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ}
      (k * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) := by
  sorry

end Coelestis.Surface
