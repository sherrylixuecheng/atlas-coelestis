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
