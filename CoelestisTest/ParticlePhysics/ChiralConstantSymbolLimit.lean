import Coelestis.ParticlePhysics.ChiralConstantSymbolLimit

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

open Filter
open scoped Topology

example : Tendsto (fun t : ℝ => (Real.exp t - 1 - t) / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  simpa using chiral_scalar_heat_remainder_limit 1

example : (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i) = 0 := by norm_num [Fin.sum_univ_two]

/-- Weights (1, 1, -2) and eigenvalues (1, -1, 0) cancel the zeroth and first
moments; the quadratic moment leaves the nonzero regulated limit 1. -/
example : Tendsto (fun t : ℝ => (∑ i : Fin 3, (![1, 1, -2] : Fin 3 → ℝ) i *
      Real.exp (t * (![1, -1, 0] : Fin 3 → ℝ) i)) / t ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have h := chiral_diagonal_heat_limit (![1, 1, -2] : Fin 3 → ℝ) (![1, -1, 0] : Fin 3 → ℝ)
    (by simp [Fin.sum_univ_three]; norm_num) (by simp [Fin.sum_univ_three])
  have hval : (∑ i : Fin 3, (![1, 1, -2] : Fin 3 → ℝ) i *
      ((![1, -1, 0] : Fin 3 → ℝ) i ^ 2 / 2)) = 1 := by
    simp [Fin.sum_univ_three]
    norm_num
  rwa [hval] at h

end Coelestis.ParticlePhysics
