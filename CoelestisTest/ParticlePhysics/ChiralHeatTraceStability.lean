import Coelestis.ParticlePhysics.ChiralHeatTraceStability

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.ParticlePhysics

example : |(∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i * 2) -
    (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i * 1)| ≤
    (∑ i : Fin 2, |(![1, -1] : Fin 2 → ℝ) i|) * 1 := by
  apply chiral_heat_trace_error_bound
  intro i
  norm_num

end Coelestis.ParticlePhysics
