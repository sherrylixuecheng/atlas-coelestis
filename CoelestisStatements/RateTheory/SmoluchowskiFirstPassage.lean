import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# RT-14 · Mean first-passage time for one-dimensional Smoluchowski diffusion

On a finite interval `[a, b]` with `a < b`, take constant diffusivity `D > 0`,
inverse thermal energy `β > 0`, and potential `U` differentiable on the interval.
The assumed backward equation is `D (τ'' - β U' τ') = -1`. The boundary
conditions are reflection at `a` (`τ'(a) = 0`) and absorption at `b` (`τ(b) = 0`).
The derivatives at the endpoints refer to extensions on the real line.

The product rule converts the equation to
`(exp(-β U) τ')' = -D⁻¹ exp(-β U)`. Integrating from `a` fixes
the first integration constant, and integrating from the start `x` to `b`
fixes the second. The conclusion is the double quadrature
`D⁻¹ ∫ₓᵇ exp(β U(y)) (∫ₐʸ exp(-β U(z)) dz) dy`.
Continuity on the finite integration intervals ensures interval integrability.
The identification of the stochastic expectation with the backward equation is
assumed. The result concerns this boundary-value representation.
-/

namespace Coelestis.RateTheory

open Set MeasureTheory

/-- Any solution of the constant-diffusivity backward equation with reflection at
`a` and absorption at `b` has the double-integral first-passage time formula. -/
theorem smoluchowskiFirstPassage_eq_integral
    {a b β D : ℝ} {U U' τ slope : ℝ → ℝ}
    (_hInterval : a < b) (_hBeta : 0 < β) (_hDiffusivity : 0 < D)
    (hPotential : ∀ y ∈ Icc a b, HasDerivAt U (U' y) y)
    (hTime : ∀ y ∈ Icc a b, HasDerivAt τ (slope y) y)
    (hBackward : ∀ y ∈ Icc a b,
      HasDerivAt slope (β * U' y * slope y - D⁻¹) y)
    (hReflect : slope a = 0) (hAbsorb : τ b = 0)
    {x : ℝ} (hx : x ∈ Icc a b) :
    τ x = D⁻¹ * ∫ y in x..b, Real.exp (β * U y) *
      (∫ z in a..y, Real.exp (-(β * U z))) := by
  sorry

end Coelestis.RateTheory
