import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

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
  let weight : ℝ → ℝ := fun y => Real.exp (-(β * U y))
  have hWeightDeriv (y : ℝ) (hy : y ∈ Icc a b) :
      HasDerivAt weight (weight y * -(β * U' y)) y :=
    ((hPotential y hy).const_mul β).neg.exp
  have hWeight : ContinuousOn weight (Icc a b) := fun y hy =>
    (hWeightDeriv y hy).continuousAt.continuousWithinAt
  have hSlope : ContinuousOn slope (Icc a b) := fun y hy =>
    (hBackward y hy).continuousAt.continuousWithinAt
  have hFlux (y : ℝ) (hy : y ∈ Icc a b) :
      HasDerivAt (fun z => weight z * slope z) (-D⁻¹ * weight y) y := by
    convert (hWeightDeriv y hy).mul (hBackward y hy) using 1
    ring
  have hSlopeFormula (y : ℝ) (hy : y ∈ Icc a b) :
      slope y = -D⁻¹ * (Real.exp (β * U y) * (∫ z in a..y, weight z)) := by
    have hSub : uIcc a y ⊆ Icc a b := by
      rw [uIcc_of_le hy.1]
      exact Icc_subset_Icc le_rfl hy.2
    have hFluxIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hFlux z (hSub hz))
      ((continuousOn_const.mul (hWeight.mono hSub)).intervalIntegrable)
    rw [intervalIntegral.integral_const_mul, hReflect, mul_zero, sub_zero] at hFluxIntegral
    have hCancel : Real.exp (β * U y) * weight y = 1 := by
      dsimp [weight]
      rw [← Real.exp_add]
      simp
    calc
      slope y = Real.exp (β * U y) * (weight y * slope y) := by
        rw [← mul_assoc, hCancel, one_mul]
      _ = _ := by rw [← hFluxIntegral]; ring
  have hSub : uIcc x b ⊆ Icc a b := by
    rw [uIcc_of_le hx.2]
    exact Icc_subset_Icc hx.1 le_rfl
  have hTimeIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hTime y (hSub hy)) ((hSlope.mono hSub).intervalIntegrable)
  have hRewrite : (∫ y in x..b, slope y) =
      ∫ y in x..b, -D⁻¹ * (Real.exp (β * U y) * (∫ z in a..y, weight z)) :=
    intervalIntegral.integral_congr (fun y hy => hSlopeFormula y (hSub hy))
  rw [hRewrite, intervalIntegral.integral_const_mul, hAbsorb] at hTimeIntegral
  change τ x = D⁻¹ * ∫ y in x..b, Real.exp (β * U y) * (∫ z in a..y, weight z)
  linarith

end Coelestis.RateTheory
