import CoelestisStatements.Surface.WulffCurveSharp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# SF-09 · Wulff inequality for closed Lipschitz curves

**Theory.** Planar Wulff inequality with a general Wulff shape `W` against closed Lipschitz curves.
For bounded `W ⊆ ℝ²` with `0 ∈ interior W` and `γ : ℝ → ℝ²` Lipschitz on `[0,1]` with `γ 0 = γ 1`,
`(2A(γ)) · (2|W|) ≤ E_W(γ)²`, i.e. `E_W(γ)² ≥ 4 |W| A(γ)` with `|W|` the Lebesgue measure.

**Definitions.** Round 13's `wulffCurveEnergy W γ = ∫₀¹ h_W(deriv γ t)` and
`wulffCurveArea2 γ = ∫₀¹ γ(t) × deriv γ(t)`. `deriv γ t` is the derivative where `γ` is
differentiable and `0` elsewhere; for Lipschitz `γ` the exceptional set in `(0,1)` is null
(Rademacher), so these are the integrals of the a.e. derivative.

**Assumptions.** `W` bounded, `0 ∈ interior W`; `LipschitzOnWith K γ (Icc 0 1)`, `γ 0 = γ 1`.

**Not covered.** Absolutely continuous (non-Lipschitz) or rectifiable parametrizations; equality
case for curves; dimension three.

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffCurveLipschitz.lean`.
Also the piecewise C¹ corollary `wulff_curve_energy_sq_piecewise_C1`.

Catalogue: SF-09 (unnumbered `wulff_curve_energy_sq_lipschitz`, `wulff_curve_energy_sq_piecewise_C1`).
-/

set_option autoImplicit false

open Real NNReal

namespace Coelestis.Surface

open Set MeasureTheory Pointwise

/-- **Wulff inequality for closed Lipschitz curves (SF-09, unnumbered `wulff_curve_energy_sq_lipschitz`).** For bounded `W`
with `0 ∈ interior W` and `γ : ℝ → ℝ²` Lipschitz on `[0,1]` with `γ 0 = γ 1`:
`(2A(γ)) · (2|W|) ≤ E_W(γ)²`, i.e. `E_W(γ)² ≥ 4 · |W| · A(γ)` with `|W|` the Lebesgue measure,
`E_W(γ) = ∫₀¹ h_W(γ')` and `2A(γ) = ∫₀¹ γ × γ'` with the a.e. derivative `γ' = deriv γ`. -/
theorem wulff_curve_energy_sq_lipschitz (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ : ℝ → ℝ × ℝ) (K : ℝ≥0)
    (hlip : LipschitzOnWith K γ (Icc 0 1)) (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 := by
  sorry

/-- **Wulff inequality for closed piecewise C¹ curves** (corollary of the Lipschitz version). Breakpoints
`0 = s₀ ≤ s₁ ≤ ⋯ ≤ sₘ = 1`; on each piece `[sᵢ, sᵢ₊₁]` the curve is continuous, has derivative
`γ'ᵢ` on `(sᵢ, sᵢ₊₁)`, and `γ'ᵢ` extends continuously to `[sᵢ, sᵢ₊₁]` (one-sided derivatives may
differ at the breakpoints). Energy and area use the a.e. derivative `deriv γ`. -/
theorem wulff_curve_energy_sq_piecewise_C1 (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ : ℝ → ℝ × ℝ) (γ' : ℕ → ℝ → ℝ × ℝ) (m : ℕ) (s : ℕ → ℝ)
    (hs0 : s 0 = 0) (hsm : s m = 1) (hsmono : ∀ i < m, s i ≤ s (i + 1))
    (hcont : ∀ i < m, ContinuousOn γ (Icc (s i) (s (i + 1))))
    (hderiv : ∀ i < m, ∀ t ∈ Ioo (s i) (s (i + 1)), HasDerivAt γ (γ' i t) t)
    (hγ' : ∀ i < m, ContinuousOn (γ' i) (Icc (s i) (s (i + 1))))
    (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 := by
  sorry

end Coelestis.Surface
