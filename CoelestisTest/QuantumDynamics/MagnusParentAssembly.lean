import Coelestis.QuantumDynamics.MagnusParentAssembly
namespace Coelestis.QuantumDynamics
example (t : ℝ) (z : ℂ) :
    magnusCouplingSeries (fun _ : ℝ => (1 : ℂ)) t 1 (fun _ => z) = z * (t : ℂ) := by
  rw [magnusCouplingSeries_first]
  simp [Algebra.smul_def]
#check magnus_parent_local_assembly
#check magnus_parent_pi_resolvent_bridge
#check magnus_parent_log_certified_ball
end Coelestis.QuantumDynamics
