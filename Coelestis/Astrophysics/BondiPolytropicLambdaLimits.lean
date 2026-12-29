import Coelestis.Astrophysics.BondiPolytropicLambdaBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Order.Field

/-!
# AC-16 · Endpoint limits of the polytropic Bondi mass-flux coefficient

The coefficient from the sonic mass-flux formula is a quarter times
the exponential of three halves of a logarithmic secant slope.
As γ approaches one from above, that slope tends to the derivative
of the logarithm at one. As γ approaches five thirds from below,
the secant argument tends to infinity and the slope tends to zero.
The limits concern the mass-flux coefficient; they do not assert
convergence of the physical transonic fields.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- The polytropic coefficient tends to the isothermal Bondi coefficient. -/
theorem bondi_polytropic_lambda_tendsto_isothermal :
    Tendsto bondiPolytropicLambda (𝓝[>] (1 : ℝ)) (𝓝 isothermalBondiLambda) := by
  let b : ℝ → ℝ := fun γ => 2 / (5 - 3 * γ)
  have hbCont : ContinuousAt b 1 := by
    have hDenCont : Continuous (fun γ : ℝ => 5 - 3 * γ) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hDenOne : (5 : ℝ) - 3 * 1 ≠ 0 := by norm_num
    change ContinuousAt (fun γ : ℝ => 2 / (5 - 3 * γ)) 1
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (2 : ℝ)) 1).div
      hDenCont.continuousAt hDenOne
  have hbOne : b 1 = 1 := by norm_num [b]
  have hb : Tendsto b (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa only [hbOne] using hbCont.tendsto.mono_left nhdsWithin_le_nhds
  have hDomain : ∀ᶠ γ : ℝ in 𝓝[>] (1 : ℝ), 1 < γ ∧ γ < 5 / 3 := by
    have hId : Tendsto (fun γ : ℝ => γ) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hId.eventually
      (Iio_mem_nhds (by norm_num : (1 : ℝ) < 5 / 3))] with γ hγ hTop
    exact ⟨hγ, hTop⟩
  have hbRight : Tendsto b (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b hb
    filter_upwards [hDomain] with γ hγ
    have hDen : 0 < 5 - 3 * γ := by linarith [hγ.2]
    have hbAbove : 1 < b γ := (lt_div_iff₀ hDen).2 (by linarith [hγ.1])
    exact hbAbove.ne'
  have hSlope : Tendsto (fun y : ℝ => Real.log y / (y - 1))
      (𝓝[≠] (1 : ℝ)) (𝓝 1) := by
    have hEq : slope Real.log 1 = (fun y : ℝ => Real.log y / (y - 1)) := by
      funext y
      rw [slope_def_field, Real.log_one, sub_zero]
    simpa only [hEq, inv_one] using
      (Real.hasDerivAt_log (x := (1 : ℝ)) one_ne_zero).tendsto_slope
  have hLimit : Tendsto (fun γ => Real.exp ((3 / 2) * (Real.log (b γ) / (b γ - 1))) / 4)
      (𝓝[>] (1 : ℝ)) (𝓝 isothermalBondiLambda) := by
    have hArg : Tendsto (fun γ => (3 / 2) * (Real.log (b γ) / (b γ - 1)))
        (𝓝[>] (1 : ℝ)) (𝓝 (3 / 2 : ℝ)) := by
      simpa only [Function.comp_def, mul_one] using (hSlope.comp hbRight).const_mul (3 / 2)
    simpa only [Function.comp_def, isothermalBondiLambda] using
      ((Real.continuous_exp.tendsto (3 / 2 : ℝ)).comp hArg).div_const 4
  refine hLimit.congr' ?_
  filter_upwards [hDomain] with γ hγ
  exact (bondi_polytropic_lambda_log_form γ hγ.1 hγ.2).symm

/-- The monatomic endpoint limit of the polytropic coefficient is one quarter. -/
theorem bondi_polytropic_lambda_tendsto_monatomic :
    Tendsto bondiPolytropicLambda (𝓝[<] (5 / 3 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
  let b : ℝ → ℝ := fun γ => 2 / (5 - 3 * γ)
  have hId : Tendsto (fun γ : ℝ => γ) (𝓝[<] (5 / 3 : ℝ)) (𝓝 (5 / 3 : ℝ)) :=
    nhdsWithin_le_nhds
  have hDomain : ∀ᶠ γ : ℝ in 𝓝[<] (5 / 3 : ℝ), 1 < γ ∧ γ < 5 / 3 := by
    filter_upwards [hId.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 5 / 3)),
      self_mem_nhdsWithin] with γ hLow hHigh
    exact ⟨hLow, hHigh⟩
  have hDen : Tendsto (fun γ : ℝ => 5 - 3 * γ) (𝓝[<] (5 / 3 : ℝ)) (𝓝 0) := by
    have hZero : (5 : ℝ) - 3 * (5 / 3) = 0 := by norm_num
    simpa only [hZero] using (hId.const_mul (3 : ℝ)).const_sub 5
  have hDenPos : Tendsto (fun γ : ℝ => 5 - 3 * γ)
      (𝓝[<] (5 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hDen
    filter_upwards [hDomain] with γ hγ
    show 0 < 5 - 3 * γ
    linarith [hγ.2]
  have hb : Tendsto b (𝓝[<] (5 / 3 : ℝ)) atTop := by
    have hInv := tendsto_inv_nhdsGT_zero.comp hDenPos
    simpa only [b, Function.comp_def, div_eq_mul_inv] using
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hInv
  have hSlope : Tendsto (fun y : ℝ => Real.log y / (y - 1)) atTop (𝓝 0) := by
    have hLog : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hInv : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hRatio : Tendsto (fun y : ℝ => (Real.log y / y) / (1 - y⁻¹)) atTop (𝓝 0) := by
      have hDiv := hLog.div (hInv.const_sub 1) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      change Tendsto (fun y : ℝ => (Real.log y / y) / (1 - y⁻¹)) atTop
        (𝓝 ((0 : ℝ) / (1 - 0))) at hDiv
      simpa only [zero_div] using hDiv
    refine hRatio.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hy₀ : y ≠ 0 := (zero_lt_one.trans hy).ne'
    have hSub : y - 1 ≠ 0 := (sub_pos.mpr hy).ne'
    have hOne : 1 - y⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ hy))
    field_simp [hy₀, hSub, hOne] <;> ring
  have hLimit : Tendsto (fun γ => Real.exp ((3 / 2) * (Real.log (b γ) / (b γ - 1))) / 4)
      (𝓝[<] (5 / 3 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
    have hArg : Tendsto (fun γ => (3 / 2) * (Real.log (b γ) / (b γ - 1)))
        (𝓝[<] (5 / 3 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (hSlope.comp hb).const_mul (3 / 2)
    simpa only [Function.comp_def, Real.exp_zero] using
      ((Real.continuous_exp.tendsto 0).comp hArg).div_const 4
  refine hLimit.congr' ?_
  filter_upwards [hDomain] with γ hγ
  exact (bondi_polytropic_lambda_log_form γ hγ.1 hγ.2).symm

end Coelestis.Astrophysics
