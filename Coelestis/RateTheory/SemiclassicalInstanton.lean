import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# RT-13 · Finite Gaussian fluctuation factors in semiclassical instanton rates

Take the instanton and reactant Gaussian fluctuation models in diagonal normal-mode
coordinates. Each included Hessian eigenvalue is strictly positive. The two sets of
modes may have different sizes. The Gaussian weight for an eigenvalue `κᵢ` is
`exp(-κᵢ xᵢ²/(2ℏ))` with `ℏ > 0`.

In the assumed leading semiclassical rate, the Gaussian integral at the instanton
is divided by the reactant's Gaussian integral and multiplied by the action weight
`exp(-ΔS/ℏ)`. The supplied normalization absorbs all factors from modes outside
these integrals, including any collective-coordinate and unstable-mode factors.
Product integration gives the Hessian eigenvalue products and the dimension-dependent
Gaussian normalization. The action difference and the projected spectra are inputs.
Existence of an instanton, the treatment of zero and negative modes, the full path
integral and its semiclassical error are outside the model.
-/

open scoped BigOperators
open MeasureTheory

namespace Coelestis.RateTheory

/-- Gaussian weight integrated over the included positive normal modes. -/
noncomputable def instantonGaussianIntegral {ι : Type*} [Fintype ι]
    (ℏ : ℝ) (κ : ι → ℝ) : ℝ :=
  ∫ x : ι → ℝ, Real.exp (∑ i, -(κ i / (2 * ℏ)) * x i ^ 2)

/-- The finite Gaussian integral is the square root of the inverse curvature product
times one factor of `2πℏ` per mode, inside the square root. -/
theorem instantonGaussianIntegral_eq {ι : Type*} [Fintype ι]
    (ℏ : ℝ) (κ : ι → ℝ) (hℏ : 0 < ℏ) (hκ : ∀ i, 0 < κ i) :
    instantonGaussianIntegral ℏ κ =
      Real.sqrt ((2 * Real.pi * ℏ) ^ Fintype.card ι / ∏ i, κ i) := by
  unfold instantonGaussianIntegral
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (f := fun i (x : ℝ) ↦
    Real.exp (-(κ i / (2 * ℏ)) * x ^ 2))]
  simp_rw [integral_gaussian]
  have hMode (i : ι) : Real.pi / (κ i / (2 * ℏ)) = (2 * Real.pi * ℏ) / κ i := by
    field_simp [(hκ i).ne', hℏ.ne']
  simp_rw [hMode]
  rw [← Real.sqrt_prod Finset.univ (fun i _ ↦ by
    exact div_nonneg (by positivity) (hκ i).le)]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

/-- The assumed harmonic instanton rate has the finite fluctuation determinant
ratio, with the Gaussian normalization for each set of included modes. -/
theorem semiclassicalInstantonRate_eq {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (ℏ ΔS normalization rate : ℝ) (instanton : ι → ℝ) (reactant : ρ → ℝ)
    (hℏ : 0 < ℏ) (hInstanton : ∀ i, 0 < instanton i)
    (hReactant : ∀ j, 0 < reactant j)
    (hRate : rate = normalization *
      (instantonGaussianIntegral ℏ instanton / instantonGaussianIntegral ℏ reactant) *
      Real.exp (-ΔS / ℏ)) :
    rate = normalization *
      (Real.sqrt ((2 * Real.pi * ℏ) ^ Fintype.card ι / ∏ i, instanton i) /
        Real.sqrt ((2 * Real.pi * ℏ) ^ Fintype.card ρ / ∏ j, reactant j)) *
      Real.exp (-ΔS / ℏ) := by
  rw [hRate, instantonGaussianIntegral_eq ℏ instanton hℏ hInstanton,
    instantonGaussianIntegral_eq ℏ reactant hℏ hReactant]

end Coelestis.RateTheory
