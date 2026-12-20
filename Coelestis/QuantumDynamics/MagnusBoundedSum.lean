import Coelestis.QuantumDynamics.MagnusLocalConvergence
namespace Coelestis.QuantumDynamics
set_option autoImplicit false
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [CompleteSpace B] [NormOneClass B]
/-- On any certified convergence ball, the Magnus coefficient series sums to
 the logarithm of the ordered Dyson increment. -/
theorem magnus_series_sum_eq_log_of_certified_ball (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0) (hrPos : 0 < r)
    (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.log 2)
    (z : ℂ) (hz : ‖z‖ < (r : ℝ)) :
    ∑' n, magnusCouplingSeries A t n (fun _ => z) =
      NormedSpace.log (1 + (dysonCouplingIncrement A t).sum z) := by
  have hball := hasFPowerSeriesOnBall_magnusCouplingSeries A hA t ht r hrPos hr
  have hzmem : z ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.eball_coe, mem_ball_zero_iff]
    exact hz
  have hsum := hball.2 hzmem
  simpa [Metric.mem_eball, dist_zero_right] using hsum
end Coelestis.QuantumDynamics
