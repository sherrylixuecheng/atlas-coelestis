import Coelestis.QuantumDynamics.MagnusLocalConvergence
namespace Coelestis.QuantumDynamics
set_option autoImplicit false
/-- The Magnus coupling series converges at every radius strictly below `log 2 / L`. -/
theorem magnus_radius_of_integrated_norm_lt (A : ℝ → B) [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] (hA : Continuous A) (t : ℝ) (ht : 0 ≤ t)
    (r : ℝ≥0) (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.log 2) :
    (r : ℝ≥0∞) ≤ (magnusCouplingSeries A t).radius :=
  magnusCouplingSeries_radius_ge A hA t ht r hr
end Coelestis.QuantumDynamics
