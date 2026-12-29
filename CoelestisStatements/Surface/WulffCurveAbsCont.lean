import CoelestisStatements.Surface.WulffCurveLipschitz

/-!
# SF-09 · Wulff inequality for closed absolutely continuous curves; inscribed polygons at equality

**Theory.** Planar Wulff inequality with a general Wulff shape `W` against closed curves whose
coordinates are absolutely continuous on `[0,1]`: `(2A(γ)) · (2|W|) ≤ E_W(γ)²` with `|W|` the
Lebesgue measure, `E_W(γ) = ∫₀¹ h_W(γ')`, `2A(γ) = ∫₀¹ γ × γ'` (round 13's `wulffCurveEnergy`,
`wulffCurveArea2`, `γ' = deriv γ`). Integrability of `‖γ'‖` is a consequence, not a hypothesis.

**Equality, partial result.** At equality, the Jensen defect `E_W(γ) − E_W(Pₙ)` and the polygonal
Wulff deficit `E_W(Pₙ)² − (2A(Pₙ))(2|W|)` of the uniform inscribed polygons `Pₙ` (vertices
`γ(k/n)`) tend to `0`.

**Assumptions.** `W` bounded, `0 ∈ interior W`; `AbsolutelyContinuousOnInterval` for both
coordinates of `γ` on `[0,1]`; `γ 0 = γ 1`.

**Not covered.** Rectifiable (BV) parametrizations; the characterisation of the equality case
(γ traces `∂(c + kW)`); dimension three.

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffCurveAbsCont.lean`.

Catalogue: SF-09 (proposed SF-09.17, `wulff_curve_eq_mesh`).
-/

set_option autoImplicit false

open Real NNReal Filter Topology

namespace Coelestis.Surface

open Set MeasureTheory Pointwise Interval

/-- Crystalline energy `∑ₖ h_W(γ(tₖ₊₁) − γ(tₖ))` of the inscribed polygon with vertices
`γ(tₖ)`, `tₖ = k/n`, `k = 0, …, n`. -/
noncomputable def wulffCurveMeshEnergy (W : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, wulffSetSupportVec W (γ (((k + 1 : ℕ) : ℝ) / n) - γ ((k : ℝ) / n))

/-- Twice the signed (shoelace) area `∑ₖ γ(tₖ) × γ(tₖ₊₁)` of the same inscribed polygon. -/
noncomputable def wulffCurveMeshArea2 (γ : ℝ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, wulffPolyCross (γ ((k : ℝ) / n)) (γ (((k + 1 : ℕ) : ℝ) / n))

/-- **Wulff inequality for closed absolutely continuous curves (SF-09, proposed SF-09.17).** For
bounded `W` with `0 ∈ interior W` and `γ : ℝ → ℝ²` whose coordinates are absolutely continuous on
`[0,1]`, with `γ 0 = γ 1`: `(2A(γ)) · (2|W|) ≤ E_W(γ)²`, where `E_W(γ) = ∫₀¹ h_W(γ')`,
`2A(γ) = ∫₀¹ γ × γ'`, `γ' = deriv γ` (the a.e. derivative) and `|W|` is the Lebesgue measure. -/
theorem wulff_curve_energy_sq_absCont (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ : ℝ → ℝ × ℝ)
    (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 := by
  sorry

/-- **Equality forces asymptotically extremal inscribed polygons (SF-09, unnumbered `wulff_curve_eq_mesh`).**
Hypotheses of SF-09.17 and equality `(2A(γ))(2|W|) = E_W(γ)²`. Then for the uniform inscribed
polygons `Pₙ` (vertices `γ(k/n)`): the Jensen defect `E_W(γ) − E_W(Pₙ)` and the polygonal Wulff
deficit `E_W(Pₙ)² − (2A(Pₙ))(2|W|)` both tend to `0` as `n → ∞`. -/
theorem wulff_curve_eq_mesh (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ : ℝ → ℝ × ℝ)
    (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) (hclosed : γ 0 = γ 1)
    (heq : wulffCurveArea2 γ * (2 * (volume W).toReal) = wulffCurveEnergy W γ ^ 2) :
    Tendsto (fun n => wulffCurveEnergy W γ - wulffCurveMeshEnergy W γ n) atTop (𝓝 0) ∧
    Tendsto (fun n => wulffCurveMeshEnergy W γ n ^ 2 -
      wulffCurveMeshArea2 γ n * (2 * (volume W).toReal)) atTop (𝓝 0) := by
  sorry

end Coelestis.Surface
