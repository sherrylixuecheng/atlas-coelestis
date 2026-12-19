import Coelestis.ClassicalMechanics.FourierForcedTorus

open Set Filter Topology
namespace Coelestis.ClassicalMechanics

example : HasDerivAt (fun s : ℝ => 0 - 1 * Real.cos s) 0 0 := by
  simpa using fourier_forced_torus_action (fun _ : Unit => 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 1) (by simp) 0 0

example : |((2 : ℝ) * 3) / (-2)| = 3 := by norm_num

end Coelestis.ClassicalMechanics
