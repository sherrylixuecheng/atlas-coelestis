import Coelestis.Plasma.VlasovCoulombFieldBound

/-! # PL-15 · Vacuum and origin checks for the Coulomb field -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory

example : vlasovCoulombKernel 0 = 0 := by
  simp [vlasovCoulombKernel]

example :
    Integrable (fun x : VlasovVelocity3 => (0 : ℝ) • vlasovCoulombKernel x) ∧
      ‖∫ x : VlasovVelocity3, (0 : ℝ) • vlasovCoulombKernel x‖ ≤
        0 * (4 * Real.pi) * 1 + (∫ _ : VlasovVelocity3, (0 : ℝ)) / (1 : ℝ) ^ 2 := by
  exact vlasov_coulomb_field_bound (fun _ => 0) 0 1 (by norm_num) (by norm_num)
    (fun _ => le_rfl) (fun _ => le_rfl) (by simp)

example :
    ‖vlasovCoulombKernel (EuclideanSpace.single (0 : Fin 3) (2 : ℝ))‖ = 1 / 4 := by
  rw [vlasov_coulomb_kernel_norm]
  change (‖PiLp.single (β := fun _ : Fin 3 => ℝ) 2 0 (2 : ℝ)‖ ^ 2)⁻¹ = 1 / 4
  rw [PiLp.norm_single]
  norm_num

/-! PL-60: the uniform unit ball of charge, `ρ = 1_{B(0,1)}`, with `M = 1` and positive mass. -/

private noncomputable def ballDensity : VlasovVelocity3 → ℝ :=
  (Metric.closedBall (0 : VlasovVelocity3) 1).indicator 1

private lemma ballDensity_integrable : Integrable ballDensity :=
  (continuous_one.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).integrable_indicator
    Metric.isClosed_closedBall.measurableSet

private lemma ballDensity_nonneg (x : VlasovVelocity3) : 0 ≤ ballDensity x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

private lemma ballDensity_le (x : VlasovVelocity3) : ballDensity x ≤ 1 :=
  Set.indicator_le_self' (fun _ _ => zero_le_one) x

private lemma ballDensity_mass_pos : 0 < ∫ x, ballDensity x := by
  rw [ballDensity, integral_indicator_one Metric.isClosed_closedBall.measurableSet]
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    measure_closedBall_lt_top.ne

example :
    Integrable (fun x => ballDensity x • vlasovCoulombKernel x) ∧
      ‖∫ x, ballDensity x • vlasovCoulombKernel x‖ ≤
        1 * (4 * Real.pi) * 1 + (∫ x, ballDensity x) / (1 : ℝ) ^ 2 :=
  vlasov_coulomb_field_bound ballDensity 1 1 zero_le_one one_pos ballDensity_nonneg
    ballDensity_le ballDensity_integrable

example :
    ‖∫ x, ballDensity x • vlasovCoulombKernel x‖ ^ 3 ≤
      8 * (4 * Real.pi * 1) ^ 2 * (∫ x, ballDensity x) :=
  vlasov_coulomb_field_interpolation ballDensity 1 one_pos ballDensity_nonneg ballDensity_le
    ballDensity_integrable ballDensity_mass_pos

end CoelestisTest.Plasma
