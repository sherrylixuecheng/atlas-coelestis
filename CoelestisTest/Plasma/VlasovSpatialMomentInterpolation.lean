import Coelestis.Plasma.VlasovSpatialMomentInterpolation

/-! PL-47 · Tests for `vlasov_density_power_le_local_moment` and
`vlasov_spatial_density_power_integral`.

Witness: the uniform phase-space density `f = 1` on the unit velocity ball, bounded by
`M = 1`, with moment order `m = 0`; every hypothesis is discharged, including positivity
of the moment (the ball has positive finite volume). Known answers: a single spatial
point (Dirac measure) with density 2 and moment 4. -/

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Filter Metric

/-- Uniform density one on the unit velocity ball. -/
private noncomputable def ballDensity : VlasovVelocity3 → ℝ :=
  (ball (0 : VlasovVelocity3) 1).indicator fun _ => 1

private lemma ballDensity_integrable : Integrable ballDensity :=
  (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

example :
    (∫ v, ballDensity v) ^ ((((0 : ℕ) : ℝ) + 3) / 3) ≤
      (2 * (4 * Real.pi / 3) * 1) ^ ((((0 : ℕ) : ℝ) + 3) / 3) *
        ((∫ v, ‖v‖ ^ (0 : ℕ) * ballDensity v) / ((4 * Real.pi / 3) * 1)) := by
  refine vlasov_density_power_le_local_moment ballDensity 1 0 one_pos ?_ ?_
    ballDensity_integrable ?_ ?_
  · intro v
    unfold ballDensity Set.indicator
    split_ifs <;> norm_num
  · intro v
    unfold ballDensity Set.indicator
    split_ifs <;> norm_num
  · simpa only [pow_zero, one_mul] using ballDensity_integrable
  · simp only [pow_zero, one_mul]
    rw [ballDensity, integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one,
      measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

-- Known answers for the density profile.
example : ballDensity 0 = 1 := by
  simp [ballDensity]

-- Spatial integration at a single point: density 2, moment 4, exponent 2.
example :
    (∫ _ : ℝ, (2 : ℝ) ^ (2 : ℝ) ∂Measure.dirac (0 : ℝ)) ≤
      (1 : ℝ) * ∫ _ : ℝ, (4 : ℝ) ∂Measure.dirac (0 : ℝ) :=
  (vlasov_spatial_density_power_integral (Measure.dirac (0 : ℝ)) (fun _ => 2) (fun _ => 4)
    2 1 zero_le_one (integrable_const _) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by norm_num)
    (ae_of_all _ fun _ => by norm_num [Real.rpow_two])).2

example :
    (∫ _ : ℝ, (2 : ℝ) ^ (2 : ℝ) ∂Measure.dirac (0 : ℝ)) ≤
      (1 : ℝ) * ∫ _ : ℝ, (4 : ℝ) ∂Measure.dirac (0 : ℝ) := by
  norm_num [Real.rpow_two]

end Coelestis.Plasma
