import Coelestis.QuantumDynamics.MagnusLocalConvergence
import Coelestis.QuantumDynamics.MagnusPiResolventBridge
import Coelestis.QuantumDynamics.MagnusBoundedSum
set_option autoImplicit false
open scoped ENNReal NNReal Nat
open FormalMultilinearSeries MeasureTheory Filter Topology
namespace Coelestis.QuantumDynamics
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [CompleteSpace B] [NormOneClass B]
/-- Human reference: the local logarithmic Magnus expansion and its `log 2`
majorant follow Blanes, Casas, Oteo and Ros, Phys. Rep. 470 (2009), §2.7,
https://doi.org/10.1016/j.physrep.2008.11.001.  This assembly states only
the proved local radius, coefficient summability, and linear-coefficient
identity; the global π bound remains outside scope. -/
theorem magnus_parent_local_assembly (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0)
    (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.log 2)
    (z : ℂ) (hz : ‖z‖ * magnusIntegratedNorm A t < Real.log 2) :
    (r : ℝ≥0∞) ≤ (magnusCouplingSeries A t).radius ∧
      Summable (fun n => ‖magnusCouplingSeries A t n (fun _ => z)‖) ∧
      magnusCouplingSeries A t 1 (fun _ => z) = z • (∫ s in 0..t, A s) := by
  exact ⟨magnusCouplingSeries_radius_ge A hA t ht r hr,
    summable_norm_magnusCouplingSeries A hA t ht z hz,
    magnusCouplingSeries_first A t z⟩

/-- The Magnus/Blanes route supplies only the certified π-bounded resolvent segment.
It does not assert convergence of the Magnus series at π. -/
theorem magnus_parent_pi_resolvent_bridge : _ := by
  exact magnus_pi_resolvent_bridge

/-- Conditional logarithm identity on the certified `log 2` ball.
This is a local branch statement, not a global π-convergence theorem. -/
theorem magnus_parent_log_certified_ball : _ := by
  exact magnus_series_sum_eq_log_of_certified_ball

end Coelestis.QuantumDynamics
