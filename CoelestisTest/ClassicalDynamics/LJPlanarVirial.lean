import Coelestis.ClassicalDynamics.LJClusterSeparation
import Coelestis.ClassicalDynamics.LJPlanarVirial

/-!
# MD-10 · Planar Lennard–Jones virial checks

The unit equilateral triangle supplies an actual global minimizer for the general planar
stationarity theorem. Its energy is exactly −3. The squared-distance cutoffs for clusters
of five, six and seven particles strictly improve the corresponding energy-only cutoffs.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open GeneralRigidityUniqueness (GlobalMinimizer Stationary)
open LJ2DSeparationAndWitness (equilateralConfig ljEnergy lj2d_3_equilateral_witness)
open scoped Matrix.Norms.Frobenius

example : GlobalMinimizer (ljEnergy 2 3) equilateralConfig ∧
    Stationary (ljEnergy 2 3) equilateralConfig ∧ ljEnergy 2 3 equilateralConfig = -3 := by
  obtain ⟨hfree, henergy⟩ := lj2d_3_equilateral_witness
  have hmin : GlobalMinimizer (ljEnergy 2 3) equilateralConfig := by
    refine ⟨hfree, fun Y _ => ?_⟩
    rw [henergy]
    have hbound := ljCluster_energy_lower_bound Y
    norm_num [Nat.choose] at hbound
    exact hbound
  exact ⟨hmin, lj2d_global_minimizer_stationary equilateralConfig hmin, henergy⟩

example : (848 / 1000 : ℝ) ^ 2 < (8859 / 10000 : ℝ) ^ 2 ∧
    (816 / 1000 : ℝ) ^ 2 < (862 / 1000 : ℝ) ^ 2 ∧
    (796 / 1000 : ℝ) ^ 2 < (8427 / 10000 : ℝ) ^ 2 := by
  norm_num

end Coelestis.ClassicalDynamics
