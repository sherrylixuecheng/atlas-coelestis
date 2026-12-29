import Coelestis.Astrophysics.BondiAccretion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# AC-16 · Bounds and monotonicity of the polytropic Bondi coefficient

For `1 < γ < 5/3`, the dimensionless coefficient in the normalized
sonic mass flux can be expressed as one quarter of the exponential
of a logarithmic secant slope. The explicit coefficient is strictly
decreasing with the polytropic index and lies between the monatomic
constant `1/4` and the isothermal coefficient. This concerns the
coefficient in the supplied sonic formula, independently of the
construction of a global transonic flow.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Astrophysics

/-- Dimensionless coefficient from the local polytropic sonic mass flux. -/
noncomputable def bondiPolytropicLambda (γ : ℝ) : ℝ :=
  let b := 2 / (5 - 3 * γ)
  b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b

/-- The existing expression depends exponentially on the logarithmic secant slope at `b`. -/
theorem bondi_polytropic_lambda_log_form (γ : ℝ) (hγ : 1 < γ) (hTop : γ < 5 / 3) :
    let b := 2 / (5 - 3 * γ)
    bondiPolytropicLambda γ = Real.exp ((3 / 2) * (Real.log b / (b - 1))) / 4 := by
  let b := 2 / (5 - 3 * γ)
  have hDen : 0 < 5 - 3 * γ := by linarith
  have hGamma : 0 < γ - 1 := sub_pos.mpr hγ
  have hb : 0 < b := div_pos (by norm_num) hDen
  have hbSub : b - 1 = 3 * (γ - 1) / (5 - 3 * γ) := by
    unfold b
    field_simp [hDen.ne'] <;> ring
  have hExponent : 1 / (γ - 1) + 1 / 2 - 2 = (3 / 2) / (b - 1) := by
    rw [hbSub]
    field_simp [hDen.ne', hGamma.ne'] <;> ring
  change b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b =
    Real.exp ((3 / 2) * (Real.log b / (b - 1))) / 4
  calc
    _ = (b ^ (1 / (γ - 1)) * b ^ (1 / 2 : ℝ) / b ^ (2 : ℝ)) / 4 := by
      rw [Real.sqrt_eq_rpow, Real.rpow_two]
      ring
    _ = b ^ (1 / (γ - 1) + 1 / 2 - 2) / 4 := by
      rw [← Real.rpow_add hb, ← Real.rpow_sub hb]
    _ = _ := by
      rw [hExponent, Real.rpow_def_of_pos hb]
      congr 2
      ring


private theorem bondi_log_slope_strictAnti :
    StrictAntiOn (fun b : ℝ ↦ Real.log b / (b - 1)) (Ioi 1) := by
  have hD (b : ℝ) (hb : b ∈ Ioi (1 : ℝ)) :
      HasDerivAt (fun x : ℝ ↦ Real.log x / (x - 1))
        ((b⁻¹ * (b - 1) - Real.log b * 1) / (b - 1) ^ 2) b := by
    have hp : 0 < b := zero_lt_one.trans hb
    exact (Real.hasDerivAt_log hp.ne').fun_div
      ((hasDerivAt_id' b).sub_const 1) (sub_ne_zero.mpr (ne_of_gt hb))
  apply strictAntiOn_of_deriv_neg (convex_Ioi (1 : ℝ))
  · exact fun b hb ↦ (hD b hb).continuousAt.continuousWithinAt
  · intro b hb
    have hb' : b ∈ Ioi (1 : ℝ) := interior_subset hb
    have hbPos : 0 < b := zero_lt_one.trans hb'
    have hLog := Real.log_lt_sub_one_of_pos (inv_pos.mpr hbPos)
      (mt inv_eq_one.mp (ne_of_gt hb'))
    rw [Real.log_inv] at hLog
    rw [(hD b hb').deriv]
    apply div_neg_of_neg_of_pos _ (pow_pos (sub_pos.mpr hb') 2)
    rw [mul_sub, inv_mul_cancel₀ hbPos.ne', mul_one, mul_one]
    linarith only [hLog]

/-- The sonic coefficient decreases strictly as the polytropic index grows. -/
theorem bondi_polytropic_lambda_strictAnti :
    StrictAntiOn bondiPolytropicLambda (Ioo (1 : ℝ) (5 / 3)) := by
  intro a ha b hb hab
  have haDen : 0 < 5 - 3 * a := by linarith [ha.2]
  have hbDen : 0 < 5 - 3 * b := by linarith [hb.2]
  have haArg : 2 / (5 - 3 * a) ∈ Ioi (1 : ℝ) := by
    change (1 : ℝ) < 2 / (5 - 3 * a)
    apply (lt_div_iff₀ haDen).2
    linarith only [ha.1]
  have hbArg : 2 / (5 - 3 * b) ∈ Ioi (1 : ℝ) := by
    change (1 : ℝ) < 2 / (5 - 3 * b)
    apply (lt_div_iff₀ hbDen).2
    linarith only [hb.1]
  have hArg : 2 / (5 - 3 * a) < 2 / (5 - 3 * b) :=
    div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hbDen (by linarith only [hab])
  rw [bondi_polytropic_lambda_log_form a ha.1 ha.2,
    bondi_polytropic_lambda_log_form b hb.1 hb.2]
  exact div_lt_div_of_pos_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
      (bondi_log_slope_strictAnti haArg hbArg hArg) (by norm_num))) (by norm_num)

/-- The open polytropic interval lies strictly between the two endpoint constants. -/
theorem bondi_polytropic_lambda_bounds (γ : ℝ) (hγ : 1 < γ) (hTop : γ < 5 / 3) :
    (1 : ℝ) / 4 < bondiPolytropicLambda γ ∧
      bondiPolytropicLambda γ < isothermalBondiLambda := by
  let b := 2 / (5 - 3 * γ)
  have hDen : 0 < 5 - 3 * γ := by linarith
  have hb : 1 < b := (lt_div_iff₀ hDen).mpr (by linarith)
  have hLow : 0 < Real.log b / (b - 1) :=
    div_pos (Real.log_pos hb) (sub_pos.mpr hb)
  have hHigh : Real.log b / (b - 1) < 1 := by
    apply (div_lt_iff₀ (sub_pos.mpr hb)).mpr
    simpa only [one_mul] using Real.log_lt_sub_one_of_pos (zero_lt_one.trans hb) hb.ne'
  rw [bondi_polytropic_lambda_log_form γ hγ hTop, isothermalBondiLambda]
  change 1 / 4 < Real.exp ((3 / 2) * (Real.log b / (b - 1))) / 4 ∧
    Real.exp ((3 / 2) * (Real.log b / (b - 1))) / 4 < Real.exp (3 / 2) / 4
  constructor
  · exact div_lt_div_of_pos_right
      (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) hLow)) (by norm_num)
  · apply div_lt_div_of_pos_right _ (by norm_num)
    apply Real.exp_lt_exp.mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left hHigh (by norm_num : 0 < (3 : ℝ) / 2)

end Coelestis.Astrophysics
