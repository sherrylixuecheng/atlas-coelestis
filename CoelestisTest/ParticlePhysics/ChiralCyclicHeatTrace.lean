import Coelestis.ParticlePhysics.ChiralCyclicHeatTrace

/-! PP-10 nonzero grading and known regulated trace at a zero Dirac insertion. -/

set_option autoImplicit false
open NormedSpace

namespace Coelestis.ParticlePhysics

example (t : ℝ) : (1 : ℝ) * exp ((-t) • (0 : ℝ) ^ 2) = 1 := by
  have h := chiral_cyclic_heat_trace_constant (ContinuousLinearMap.id ℝ ℝ)
    (fun x y => by simp [mul_comm x y]) 1 0 (by simp) t
  simpa only [ContinuousLinearMap.id_apply] using h

end Coelestis.ParticlePhysics
