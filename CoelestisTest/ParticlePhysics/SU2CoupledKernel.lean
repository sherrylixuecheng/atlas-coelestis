import Coelestis.ParticlePhysics.SU2CoupledKernel

/-! PP-14 · The off-diagonal coupling shifts the crossing to s = 2. -/

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace Coelestis.ParticlePhysics

example : su2FourModeMatrix 1 1 0 0 2 2 *ᵥ ![0, -1, 1, 0] = 0 := by
  apply (su2_coupled_kernel_iff 1 1 0 0 2 2 one_ne_zero _).mpr
  norm_num

example : ¬ ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ su2FourModeMatrix 1 1 0 0 2 3 *ᵥ v = 0 := by
  rw [← su2_coupled_pfaffian_zero_iff 1 1 0 0 2 3 one_ne_zero,
    su2_four_mode_pfaffian_schur 1 1 0 0 2 3 one_ne_zero]
  norm_num

end Coelestis.ParticlePhysics
