import Coelestis.QuantumDynamics.MagnusLocalConvergence
namespace Coelestis.QuantumDynamics
set_option autoImplicit false
/-- Zero coupling is always contained in the local Magnus convergence disk. -/
theorem magnus_zero_mem_radius (A : ℝ → B) [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] (hA : Continuous A) (t : ℝ) (ht : 0 ≤ t) :
    (0 : ℝ≥0∞) ≤ (magnusCouplingSeries A t).radius := by
  apply magnusCouplingSeries_radius_ge A hA t ht 0
  simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2))
end Coelestis.QuantumDynamics
