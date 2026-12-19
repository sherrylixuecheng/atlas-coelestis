import Coelestis.ParticlePhysics.ChiralConstantSymbolLimit

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

open Filter
open scoped Topology

example : Tendsto (fun t : ℝ => (Real.exp t - 1 - t) / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  simpa using chiral_scalar_heat_remainder_limit 1

example : (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i) = 0 := by norm_num [Fin.sum_univ_two]

end Coelestis.ParticlePhysics
