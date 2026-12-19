import Coelestis.Microstructure.IvantsovReducedProfile

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.Microstructure.Test

private noncomputable def unitFlux (x : ℝ) : ℝ := -Real.exp (1 - x) / x

private noncomputable def unitFluxDerivative (x : ℝ) : ℝ :=
  (1 + x) * Real.exp (1 - x) / x ^ 2

private noncomputable def unitTemperature (R : ℝ) : ℝ := ∫ x in (1 : ℝ)..R, unitFlux x

private theorem unitFlux_hasDerivAt (x : ℝ) (hx : 0 < x) :
    HasDerivAt unitFlux (unitFluxDerivative x) x := by
  have hShift : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    exact (hasDerivAt_id' x).const_sub 1
  have hNumerator : HasDerivAt (fun y : ℝ => -Real.exp (1 - y)) (Real.exp (1 - x)) x := by
    have hNeg := hShift.exp.neg
    rw [mul_neg_one, neg_neg] at hNeg
    exact hNeg
  have hCoeff :
      (Real.exp (1 - x) * x - (-Real.exp (1 - x)) * 1) / x ^ 2 = unitFluxDerivative x := by
    unfold unitFluxDerivative
    congr 1
    ring
  rw [← hCoeff]
  unfold unitFlux
  exact hNumerator.fun_div (hasDerivAt_id' x) hx.ne'

private theorem unitFlux_ode (x : ℝ) (hx : 1 ≤ x) :
    x * unitFluxDerivative x + (1 + x) * unitFlux x = 0 := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  unfold unitFluxDerivative unitFlux
  field_simp [hx0] <;> ring

private theorem unitFlux_interface : unitFlux 1 = -1 := by norm_num [unitFlux]

private theorem unitFlux_measurable : Measurable unitFlux := by
  unfold unitFlux
  exact ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).measurable.neg).div
    measurable_id

private theorem unitTemperature_hasDerivAt (x : ℝ) (hx : 1 ≤ x) :
    HasDerivAt unitTemperature (unitFlux x) x := by
  have hint : IntervalIntegrable unitFlux volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro y hy
    exact (unitFlux_hasDerivAt y (zero_lt_one.trans_le hy.1)).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hint
    unitFlux_measurable.aestronglyMeasurable.stronglyMeasurableAtFilter
    (unitFlux_hasDerivAt x (zero_lt_one.trans_le hx)).continuousAt

private theorem unitFlux_integrable : IntegrableOn unitFlux (Set.Ioi 1) := by
  refine ((integrableOn_exp_neg_Ioi (1 : ℝ)).const_mul (Real.exp 1)).mono'
    unitFlux_measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  rw [unitFlux, neg_div, norm_neg, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hx₀.le)]
  rw [sub_eq_add_neg, Real.exp_add]
  exact div_le_self (mul_nonneg (Real.exp_pos 1).le (Real.exp_pos (-x)).le) hx.le

/-- At unit Péclet number, the drop from the interface to coordinate two is strictly positive. -/
example :
    unitTemperature 1 - unitTemperature 2 =
      Real.exp 1 * (∫ x in (1 : ℝ)..2, Real.exp (-x) / x) ∧
    0 < unitTemperature 1 - unitTemperature 2 := by
  have hDrop : unitTemperature 1 - unitTemperature 2 =
      Real.exp 1 * ∫ x in (1 : ℝ)..2, Real.exp (-x) / x := by
    simpa only [one_mul] using
      ivantsov_reduced_temperature_drop unitTemperature unitFlux unitFluxDerivative 1 2
        one_pos (by norm_num) (fun x hx => unitTemperature_hasDerivAt x hx.1)
        (fun x hx => unitFlux_hasDerivAt x (zero_lt_one.trans_le hx.1))
        (fun x hx => unitFlux_ode x hx.1) unitFlux_interface
  refine ⟨hDrop, ?_⟩
  rw [hDrop]
  apply mul_pos (Real.exp_pos 1)
  apply intervalIntegral.integral_pos (by norm_num)
  · exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun x hx => (zero_lt_one.trans_le hx.1).ne')
  · exact fun x hx => div_nonneg (Real.exp_pos _).le (zero_lt_one.trans hx.1).le
  · exact ⟨1, ⟨le_rfl, by norm_num⟩, div_pos (Real.exp_pos _) one_pos⟩

/-- The same profile converges to its improper integral and satisfies the undercooling formula. -/
example :
    unitTemperature 1 - (∫ x in Set.Ioi (1 : ℝ), unitFlux x) =
      Real.exp 1 * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) / x := by
  simpa only [one_mul] using
    ivantsov_reduced_undercooling unitTemperature unitFlux unitFluxDerivative
      1 (∫ x in Set.Ioi (1 : ℝ), unitFlux x) one_pos unitTemperature_hasDerivAt
      (fun x hx => unitFlux_hasDerivAt x (zero_lt_one.trans_le hx)) unitFlux_ode
      unitFlux_interface (intervalIntegral_tendsto_integral_Ioi 1 unitFlux_integrable tendsto_id)

-- At P = 1, the cross section z = 0 has radius two.
example : (Real.sqrt ((2:ℝ)^2 + 0^2 + 0^2) + 0)/2 = 1 := by
  have h := ivantsov_interface 1 2 0 zero_lt_one
  dsimp only at h
  rw [show (1:ℝ) - (2^2 + 0^2) / (4*1) = 0 by norm_num] at h
  exact h

example : ∃ T : ℝ → ℝ, T 2 = 0 ∧ HasDerivAt T (-1) 2 := by
  obtain ⟨T,w,_,hT,hw,hd,_⟩ := ivantsov_profile_exists 2 (by norm_num)
  exact ⟨T,hT,hw ▸ hd 2 le_rfl⟩

end Coelestis.Microstructure.Test
