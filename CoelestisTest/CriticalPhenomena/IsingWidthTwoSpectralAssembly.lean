import Coelestis.CriticalPhenomena.IsingWidthTwoSpectralAssembly

open Filter Matrix
open scoped Topology
open Coelestis.CriticalPhenomena

example : isingWidthTwoRate 0 = 4 := by
  have hs : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num [isingWidthTwoRate, hs]

example : Tendsto
    (fun h : ℕ => Real.log (isingTorusPartition 1 h 0) / ((h : ℝ) + 1) / 2)
    atTop (𝓝 (Real.log 4 / 2)) :=
  ising_width_two_zero_coupling_pressure
