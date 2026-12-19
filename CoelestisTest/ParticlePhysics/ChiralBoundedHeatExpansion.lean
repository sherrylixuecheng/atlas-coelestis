import Coelestis.ParticlePhysics.ChiralBoundedHeatExpansion

/-! PP-10 witness for the cubic remainder at the zero insertion. -/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open NormedSpace

example : exp (0 : ℝ) - (1 + 0 + (1 / 2 : ℝ) • (0 : ℝ) ^ 2) = 0 := by
  simp

open Filter Set
open scoped Topology

example : Tendsto (fun t : ℝ => (0 : ℝ →L[ℝ] ℝ) (exp (t • (2 : ℝ))) / t ^ 2)
    (𝓝[>] 0) (𝓝 0) := by
  simpa using chiral_bounded_heat_trace_limit (0 : ℝ →L[ℝ] ℝ) 2 (by simp) (by simp)

end Coelestis.ParticlePhysics
