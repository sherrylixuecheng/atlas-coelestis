import Coelestis.QuantumDynamics.MagnusResolventAnalytic

/-! QD-11 · The identity endpoint gives a zero integral and lies in the analytic domain. -/

open scoped unitInterval

namespace Coelestis.QuantumDynamics

example : AnalyticAt ℂ magnusResolventIntegral (1 : ℂ) :=
  analyticAt_magnusResolventIntegral 1 (fun _ => by simp)

example : magnusResolventIntegral (1 : ℂ) = 0 := by
  rw [magnusResolventIntegral_eq 1 (fun _ => by simp)]
  simp

end Coelestis.QuantumDynamics
