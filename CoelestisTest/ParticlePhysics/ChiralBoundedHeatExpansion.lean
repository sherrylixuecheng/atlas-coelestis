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

/-! A nonzero chirality functional on the commutative Banach algebra `Fin 3 → ℝ`:
weights (1, 1, -2) annihilate the unit, the insertion (1, -1, 0) has zero first
moment, and the quadratic moment is 2, so the regulated limit is 1. -/

/-- Chirality weights (1, 1, -2) as a bounded linear functional. -/
private noncomputable def chiralWeights3 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 -
    (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2

private theorem chiralWeights3_apply (x : Fin 3 → ℝ) :
    chiralWeights3 x = x 0 + x 1 - 2 * x 2 := by
  simp [chiralWeights3]

example : chiralWeights3 ≠ 0 := by
  intro h
  have := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) h
  simp [chiralWeights3_apply] at this

example : Tendsto (fun t : ℝ => chiralWeights3 (exp (t • (![1, -1, 0] : Fin 3 → ℝ))) / t ^ 2)
    (𝓝[>] 0) (𝓝 1) := by
  have h := chiral_bounded_heat_trace_limit chiralWeights3 (![1, -1, 0] : Fin 3 → ℝ)
    (by norm_num [chiralWeights3_apply]) (by norm_num [chiralWeights3_apply])
  have hval : chiralWeights3 ((![1, -1, 0] : Fin 3 → ℝ) ^ 2) / 2 = 1 := by
    norm_num [chiralWeights3_apply, Pi.pow_apply]
  rwa [hval] at h

end Coelestis.ParticlePhysics
