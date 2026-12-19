import Coelestis.Astrophysics.CMBTemperatureScaling

namespace Coelestis.Astrophysics

-- Known answer: at h ν / (k_B T) = log 2 the Planck occupation is exactly 1.
example : planckOccupation 1 1 (Real.log 2) 1 = 1 := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  unfold planckOccupation
  norm_num [h2]

-- Known answer: T = T₀ a₀ / a with T₀ = 2.725 K, a₀ = 1 and a = 1/1101 (z = 1100)
-- gives 3000.225 K, and T · a is unchanged.
example : (2.725 : ℝ) * (1 / (1 / 1101)) = 3000.225 := by norm_num

example : (2.725 : ℝ) * (1 / (1 / 1101)) * (1 / 1101) = 2.725 * 1 :=
  cmb_temperature_mul_scaleFactor (by norm_num)

-- Witness: a Planck spectrum at temperature 1 and scale factor 2, observed at scale
-- factor 1 as the Planck spectrum at temperature 2, satisfies band conservation together
-- with all other hypotheses; the theorem then returns temperature 1 · (2 / 1).
example : ∀ ν : ℝ, 0 < ν →
    planckNumberDensity 1 1 1 2 ν = planckNumberDensity 1 1 1 (1 * (2 / 1)) ν := by
  refine cmb_planck_spectrum_of_free_streaming (planckNumberDensity 1 1 1 2)
    one_pos one_pos one_pos two_pos one_pos
    (planckNumberDensity_continuousOn one_pos one_pos two_pos) ?_
  intro ν₁ ν₂ _ _
  have hpt : ∀ y : ℝ,
      planckNumberDensity 1 1 1 2 (2 * y) = 2 ^ 2 * planckNumberDensity 1 1 1 1 y := by
    intro y
    have hred := planckNumberDensity_redshift (h := 1) (c := 1) (kB := 1) (T := 1)
      (two_ne_zero : (2 : ℝ) ≠ 0) (2 * y)
    rw [one_mul, mul_div_cancel_left₀ y (two_ne_zero : (2 : ℝ) ≠ 0)] at hred
    exact hred.symm
  have hL : (∫ x in 2 * ν₁..2 * ν₂, planckNumberDensity 1 1 1 2 x) =
      2 * ∫ y in ν₁..ν₂, planckNumberDensity 1 1 1 2 (2 * y) := by
    rw [intervalIntegral.integral_comp_mul_left (planckNumberDensity 1 1 1 2)
      (two_ne_zero : (2 : ℝ) ≠ 0), smul_eq_mul, mul_inv_cancel_left₀ two_ne_zero]
  rw [div_one, one_pow, one_mul, hL]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  ring

-- Known answer: the Planck number density at temperature 2 equals four times the
-- one at temperature 1 evaluated at half the frequency.
example (ν : ℝ) :
    (2 : ℝ) ^ 2 * planckNumberDensity 1 1 1 1 (ν / 2) = planckNumberDensity 1 1 1 (1 * 2) ν :=
  planckNumberDensity_redshift two_ne_zero ν

-- Doubling the temperature multiplies the energy density by 16.
example :
    radiationEnergyDensity 1 (planckNumberDensity 1 1 1 (1 * 2)) =
      2 ^ 4 * radiationEnergyDensity 1 (planckNumberDensity 1 1 1 1) :=
  planck_energyDensity_scaling two_pos

end Coelestis.Astrophysics
