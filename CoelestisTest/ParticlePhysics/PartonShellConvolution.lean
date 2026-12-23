import Coelestis.ParticlePhysics.PartonShellConvolution

/-! PP-22 · A constant unit test recovers the nontrivial reciprocal slope. -/
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace Coelestis.ParticlePhysics

example :
    Tendsto (fun ε : ℝ => ∫ ξ,
      Coelestis.QuantumFieldTheory.scalarPropagatorJump (2 * (ξ - 1)) ε)
      (𝓝[>] 0) (𝓝 (-(Real.pi : ℂ) * Complex.I)) := by
  convert parton_affine_shell_jump (BoundedContinuousFunction.const ℝ (1 : ℝ)) 1 2
    (by norm_num) using 1 <;> norm_num <;> ring

end Coelestis.ParticlePhysics
