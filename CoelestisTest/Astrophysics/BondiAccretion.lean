import Coelestis.Astrophysics.BondiAccretion

/-!
# Tests for AC-16 · Bondi accretion (isothermal case)

Numerical fixtures in place of measured constants, with `G = M = c = ρ∞ = 1`.

* Known answers: `r_s = GM/(2c²) = 1/2` and `Ṁ = 4π λ G² M² ρ∞ / c³ = π e^{3/2}`.
* Non-vacuity of the global hypotheses of the wind equation: the static isothermal
  atmosphere `v ≡ 0`, `ρ(r) = ρ∞ e^{GM/(c² r)} = e^{1/r}`, `Ṁ = 0` satisfies continuity
  and the Bernoulli integral on `r > 0` and is differentiable.
* Non-vacuity of the sonic-point hypotheses: `ρ ≡ e^{3/2}`, `v ≡ 1` satisfy continuity
  (with `Ṁ = π e^{3/2}`) and Bernoulli at `r_s = 1/2`, and `v(r_s) = c`; the accretion-rate
  theorem then returns the known answer.
-/

namespace Coelestis.Astrophysics.Test

/-- Known answer: `r_s = GM/(2c²) = 1/2` for `G = M = c = 1`. -/
private theorem sonicRadius_one : sonicRadius 1 1 1 = 1 / 2 := by
  rw [sonicRadius]; norm_num

/-- Known answer: `4π λ G² M² ρ∞ / c³ = π e^{3/2}` for `G = M = c = ρ∞ = 1`. -/
example : 4 * Real.pi * isothermalBondiLambda * 1 ^ 2 * 1 ^ 2 * 1 / 1 ^ 3 =
    Real.pi * Real.exp (3 / 2) := by
  rw [isothermalBondiLambda]; ring

/-- The numerator of the wind equation vanishes at `r = 1/2` for `G = M = c = 1`. -/
example : 2 * (1 : ℝ) ^ 2 * (1 / 2) - 1 * 1 = 0 :=
  (sonic_numerator_eq_zero_iff (G := 1) (M := 1) one_ne_zero).mpr sonicRadius_one.symm

/-- Static isothermal atmosphere density `e^{1/r}` (`G = M = c = ρ∞ = 1`). -/
private noncomputable def hydroDensity (r : ℝ) : ℝ := Real.exp r⁻¹

/-- Static atmosphere: zero inflow speed. -/
private noncomputable def hydroSpeed (_ : ℝ) : ℝ := 0

private theorem hydro_cont :
    ∀ r : ℝ, 0 < r → 4 * Real.pi * r ^ 2 * hydroDensity r * hydroSpeed r = 0 := by
  intro r _
  simp [hydroSpeed]

private theorem hydro_bern : ∀ r : ℝ, 0 < r →
    hydroSpeed r ^ 2 / 2 + (1 : ℝ) ^ 2 * Real.log (hydroDensity r) - 1 * 1 / r =
      (1 : ℝ) ^ 2 * Real.log 1 := by
  intro r _
  simp [hydroSpeed, hydroDensity]

private theorem hydro_density_deriv :
    HasDerivAt hydroDensity (Real.exp (1 : ℝ)⁻¹ * -((1 : ℝ) ^ 2)⁻¹) 1 :=
  (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).exp

/-- Non-vacuity: the hypotheses of the wind equation hold together for the static
atmosphere, and the theorem applies (both sides vanish since `v ≡ 0`, `v' = 0`). -/
example : (1 : ℝ) ^ 2 * (hydroSpeed 1 ^ 2 - 1 ^ 2) * 0 =
    hydroSpeed 1 * (2 * 1 ^ 2 * 1 - 1 * 1) :=
  bondi_isothermal_wind_equation hydro_cont hydro_bern one_pos (Real.exp_pos _)
    hydro_density_deriv (hasDerivAt_const 1 (0 : ℝ))

/-- Constant density `e^{3/2}` (the sonic-point value for `ρ∞ = 1`). -/
private noncomputable def sonicDensity (_ : ℝ) : ℝ := Real.exp (3 / 2)

/-- Constant speed equal to the sound speed `c = 1`. -/
private noncomputable def sonicSpeed (_ : ℝ) : ℝ := 1

private theorem sonic_bern :
    sonicSpeed (sonicRadius 1 1 1) ^ 2 / 2 +
        (1 : ℝ) ^ 2 * Real.log (sonicDensity (sonicRadius 1 1 1)) -
      1 * 1 / sonicRadius 1 1 1 = (1 : ℝ) ^ 2 * Real.log 1 := by
  rw [sonicRadius_one]
  norm_num [sonicSpeed, sonicDensity]

private theorem sonic_cont :
    4 * Real.pi * sonicRadius 1 1 1 ^ 2 * sonicDensity (sonicRadius 1 1 1) *
      sonicSpeed (sonicRadius 1 1 1) = Real.pi * Real.exp (3 / 2) := by
  rw [sonicRadius_one, sonicDensity, sonicSpeed]
  ring

/-- Non-vacuity and known answer: the sonic-point hypotheses hold together, the sonic
density is `ρ∞ e^{3/2}`, and the accretion-rate theorem returns `Ṁ = π e^{3/2}`. -/
example : sonicDensity (sonicRadius 1 1 1) = 1 * Real.exp (3 / 2) ∧
    Real.pi * Real.exp (3 / 2) =
      4 * Real.pi * isothermalBondiLambda * 1 ^ 2 * 1 ^ 2 * 1 / 1 ^ 3 :=
  ⟨bondi_isothermal_sonic_density (ρ := sonicDensity) (v := sonicSpeed)
      one_pos one_pos one_pos one_pos (Real.exp_pos _) rfl sonic_bern,
    bondi_isothermal_accretion_rate (ρ := sonicDensity) (v := sonicSpeed)
      one_pos one_pos one_pos one_pos (Real.exp_pos _) rfl sonic_bern sonic_cont⟩

end Coelestis.Astrophysics.Test
