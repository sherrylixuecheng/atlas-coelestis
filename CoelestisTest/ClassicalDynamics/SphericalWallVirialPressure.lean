import Coelestis.ClassicalDynamics.SphericalWallVirialPressure

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open ClassicalMechanics Matrix Filter
open scoped Topology

private def stationaryParticle : ParticleSystem (Fin 1) where
  m := fun _ => 1
  x := fun _ _ => 0
  v := fun _ _ => 0
  a := fun _ _ => 0
  F := fun _ _ _ => 0
  Fe := fun _ _ => 0
  hasDerivAt_x t _ := hasDerivAt_const t 0
  hasDerivAt_v t _ := hasDerivAt_const t 0
  newton := by simp
  reaction := by simp

example : ∃ C : ℝ, ∀ t,
    |∑ i, stationaryParticle.m i * (stationaryParticle.x t i ⬝ᵥ stationaryParticle.v t i)| ≤ C := by
  exact ⟨0, by simp [stationaryParticle]⟩

example : 3 * ((4 / 3 : ℝ) * Real.pi * 2 ^ 3) * (5 / (4 * Real.pi * 2 ^ 2)) = 10 := by
  have hp := Real.pi_pos.ne'
  field_simp
  norm_num

end Coelestis.ClassicalDynamics
