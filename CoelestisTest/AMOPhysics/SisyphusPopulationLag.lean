import Coelestis.AMOPhysics.SisyphusPopulationLag

/-! # AM-23 · Equilibrium polarization and an opposing mean force -/

set_option autoImplicit false
open MeasureTheory Coelestis.AMOPhysics

example (θ : ℝ) : sisyphusStationaryPolarization 0 θ = Real.cos θ := by
  simp [sisyphusStationaryPolarization]

example :
    (∫ θ in (0 : ℝ)..Real.pi, sisyphusPolarizedForce 1 1 1 1 1 θ) / Real.pi = -(1 / 6) := by
  rw [sisyphus_stationary_mean_force]
  norm_num

/-! AM-48.4/AM-48.5 (AM-39 friction from the mean-force slope). Known answer: at `ℏ = k = Γ = 1`,
`d = 8`, `s = 1/8` the negative slope is `24`; witness: the balance theorem applies and gives `1/4`
below the Doppler energy `1/2`. -/
namespace Coelestis.AMOPhysics.Test

example : -deriv (am39MeanForce 1 1 8 1 (1 / 8)) 0 = 24 := by
  rw [am39_friction_eq_neg_slope 1 1 8 1 (1 / 8) (by norm_num) (by norm_num)]
  norm_num

example :
    sisyphusDiffusion 1 1 8 1 (1 / 8) / (-deriv (am39MeanForce 1 1 8 1 (1 / 8)) 0) = 1 / 4 ∧
    sisyphusDiffusion 1 1 8 1 (1 / 8) / (-deriv (am39MeanForce 1 1 8 1 (1 / 8)) 0) < 1 / 2 := by
  obtain ⟨hEnergy, hCriterion⟩ := am39_balance_from_mean_force 1 1 8 1 (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBelow := hCriterion.mpr (by norm_num)
  refine ⟨by rw [hEnergy]; norm_num, ?_⟩
  calc sisyphusDiffusion 1 1 8 1 (1 / 8) / (-deriv (am39MeanForce 1 1 8 1 (1 / 8)) 0)
      < 1 * (1 / 2) := hBelow
    _ = 1 / 2 := one_mul _

end Coelestis.AMOPhysics.Test
