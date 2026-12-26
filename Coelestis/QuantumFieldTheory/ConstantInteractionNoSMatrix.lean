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

Catalogue id QF-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- **QF-04 · No infinite-time limit for a constant interaction.** -/
theorem constant_interaction_no_limit (v : ℝ) (hv : v ≠ 0) :
    ¬ ∃ S : ℂ, Tendsto (fun T : ℝ => Complex.exp ((-(2 * v * T) : ℝ) * Complex.I)) atTop (𝓝 S) := by
  rintro ⟨S, hS⟩
  have hShift : Tendsto (fun T : ℝ => T + Real.pi / (2 * v) * (v / |v|)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hNeg : ∀ T : ℝ,
      Complex.exp ((-(2 * v * (T + Real.pi / (2 * v) * (v / |v|))) : ℝ) * Complex.I) =
        -Complex.exp ((-(2 * v * T) : ℝ) * Complex.I) := by
    intro T
    have hAbs : v / |v| = 1 ∨ v / |v| = -1 := by
      rcases lt_or_gt_of_ne hv with h | h
      · right
        rw [abs_of_neg h, div_neg, div_self hv]
      · left
        rw [abs_of_pos h, div_self hv]
    rcases hAbs with h | h
    · have hArg : ((-(2 * v * (T + Real.pi / (2 * v) * (v / |v|))) : ℝ) : ℂ) * Complex.I =
          ((-(2 * v * T) : ℝ) : ℂ) * Complex.I - Real.pi * Complex.I := by
        have hReal : -(2 * v * (T + Real.pi / (2 * v) * (v / |v|))) = -(2 * v * T) - Real.pi := by
          rw [h]
          field_simp <;> ring
        rw [hReal, Complex.ofReal_sub, sub_mul]
      rw [hArg, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    · have hArg : ((-(2 * v * (T + Real.pi / (2 * v) * (v / |v|))) : ℝ) : ℂ) * Complex.I =
          ((-(2 * v * T) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
        have hReal : -(2 * v * (T + Real.pi / (2 * v) * (v / |v|))) = -(2 * v * T) + Real.pi := by
          rw [h]
          field_simp <;> ring
        rw [hReal, Complex.ofReal_add, add_mul]
      rw [hArg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hOther : Tendsto (fun T : ℝ => -Complex.exp ((-(2 * v * T) : ℝ) * Complex.I)) atTop (𝓝 S) :=
    (hS.comp hShift).congr hNeg
  have hEq : S = -S := tendsto_nhds_unique hOther hS.neg
  have hZero : S = 0 := by
    have h : (2 : ℂ) * S = 0 := by linear_combination hEq
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  have hNorm : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 ‖S‖) :=
    hS.norm.congr fun T => Complex.norm_exp_ofReal_mul_I _
  have hOne : (1 : ℝ) = ‖S‖ := tendsto_nhds_unique tendsto_const_nhds hNorm
  rw [hZero, norm_zero] at hOne
  exact one_ne_zero hOne

end Coelestis.QuantumFieldTheory
