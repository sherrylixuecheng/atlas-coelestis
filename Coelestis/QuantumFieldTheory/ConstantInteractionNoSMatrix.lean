import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Tactic

/-!
# QF-04 · A bounded interaction that is not integrable in time has no S-matrix limit

Setting: one level, interaction-picture perturbation equal to the constant real number `v`. The
Dyson evolution from `-T` to `T` is `exp(-2 i v T)`, whose finite-time series converges.
`constant_interaction_no_limit`: for `v ≠ 0` it has no limit as `T → ∞`. So the hypothesis
`∫ ‖V(t)‖ dt < ∞` of the infinite-time statement cannot be replaced by boundedness.

Proof idea: shifting `T` by `π / (2 |v|)` changes the sign, so the limit would be zero, while every
value has norm one.

Catalogue id QF-04. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter

open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- **QF-04 · No infinite-time limit for a constant interaction.** -/
theorem constant_interaction_no_limit (v : ℝ) (hv : v ≠ 0) :
    ¬ ∃ S : ℂ, Tendsto (fun T : ℝ => Complex.exp ((-(2 * v * T) : ℝ) * Complex.I)) atTop (𝓝 S) := by
  let f (T : ℝ) := Complex.exp ((-(2 * v * T) : ℝ) * Complex.I)
  let s := -Real.pi / (2 * v)
  rintro ⟨S, hLimit⟩
  change Tendsto f atTop (𝓝 S) at hLimit
  have hShiftTop : Tendsto (fun T : ℝ => T + s) atTop atTop := by
    refine tendsto_atTop.2 fun B => (eventually_ge_atTop (B - s)).mono ?_
    intro T hT
    linarith
  have hShift (T : ℝ) : f (T + s) = -f T := by
    have hAngle : -(2 * v * (T + s)) = -(2 * v * T) + Real.pi := by
      dsimp [s]
      field_simp [hv] <;> ring
    simp only [f, hAngle, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg, mul_one]
  have hShiftLimit : Tendsto (fun T => f (T + s)) atTop (𝓝 S) := hLimit.comp hShiftTop
  simp_rw [hShift] at hShiftLimit
  have hOpp : S = -S := tendsto_nhds_unique hShiftLimit hLimit.neg
  have hZero : S = 0 := by linear_combination hOpp / 2
  have hNorm (T : ℝ) : ‖f T‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hNormLimit := hLimit.norm
  rw [hZero, norm_zero] at hNormLimit
  simp_rw [hNorm] at hNormLimit
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hNormLimit)

end Coelestis.QuantumFieldTheory
