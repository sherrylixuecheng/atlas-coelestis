import Coelestis.SolidElectronic.PeriodicDilationVirial

/-! BS-20 · One reciprocal mode and a fixed feasible ground-state branch. -/
set_option autoImplicit false
namespace Coelestis.SolidElectronic

example : periodicModeKinetic (fun _ : Fin 1 => (2 : ℝ) / 2) (fun _ => 1) = 1 / 2 := by
  norm_num [periodicModeKinetic, Fin.sum_univ_one]

example : HasDerivAt (fun t : ℝ => ((2 : ℝ) / (1 + t) ^ 2 - 1 / (1 + t)) / 3)
    (-1) 0 := by
  have h := periodic_dilation_virial (D := Unit) (fun _ => 2) (fun _ => -1)
    Set.univ (fun _ => ()) 0 0 3 (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (by simp)
  convert h using 1
  · funext t
    ring
  · norm_num

end Coelestis.SolidElectronic
