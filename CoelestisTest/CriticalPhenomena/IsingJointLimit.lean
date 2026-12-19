import Coelestis.CriticalPhenomena.IsingJointLimit
import Coelestis.CriticalPhenomena.IsingStripUnconditional

open Coelestis.CriticalPhenomena Filter
open scoped Topology

example (K : ℝ) : isingPeriodicPressure 1 3 K = isingPeriodicPressure 3 1 K :=
  ising_pressure_swap 1 3 K

example (w h : ℕ) : isingPeriodicPressure w h 0 = Real.log 2 := by
  obtain ⟨P,hP⟩ := ising_joint_pressure_bound 0
  have hp (i j : ℕ) : isingPeriodicPressure i j 0 = P :=
    dist_eq_zero.mp (le_antisymm (by simpa [isingSeamError] using hP i j) dist_nonneg)
  rw [hp]
  have ht : Tendsto (fun j => isingPeriodicPressure w j 0) atTop (𝓝 P) := by
    simp_rw [hp]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht (ising_strip_pressure_zero_coupling w)
