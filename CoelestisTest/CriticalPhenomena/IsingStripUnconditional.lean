import Coelestis.CriticalPhenomena.IsingStripUnconditional

open Coelestis.CriticalPhenomena Filter
open scoped Topology

example : Tendsto (fun h : ℕ => Real.log (isingTorusPartition 0 h 0) / ((h : ℝ) + 1))
    atTop (𝓝 (Real.log 2)) := by
  simpa using ising_strip_pressure_zero_coupling 0
