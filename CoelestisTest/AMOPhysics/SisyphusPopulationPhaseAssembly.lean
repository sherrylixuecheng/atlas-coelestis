import Coelestis.AMOPhysics.SisyphusPopulationPhaseAssembly

open MeasureTheory Coelestis.AMOPhysics

example : sisyphusStationaryPolarization 0 (Real.pi / 2) = 0 := by
  simp [sisyphusStationaryPolarization]

example :
    (∫ θ in (0 : ℝ)..Real.pi,
      sisyphusPolarizedForce 1 1 (-1) 1 0 θ) / Real.pi = 0 := by
  rw [sisyphus_stationary_mean_force]
  norm_num

