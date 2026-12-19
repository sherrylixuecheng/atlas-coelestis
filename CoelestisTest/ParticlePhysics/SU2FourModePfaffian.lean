import Coelestis.ParticlePhysics.SU2FourModePfaffian

section

open Filter Coelestis.ParticlePhysics
open scoped Topology

example : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := by
  simpa using
    (su2_paired_simple_crossing (fun t => t) (fun _ => 1) 1 rfl
      (hasDerivAt_id 0) (by norm_num) continuousAt_const (by norm_num)).2

end

/-! PP-14 checks for a nontrivial coupled crossing and its displaced zero. -/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

example (t : ℝ) : su2PfaffianFour (su2FourModeMatrix 1 1 0 0 2 (t + 2)) = t := by
  rw [su2_four_mode_pfaffian_schur _ _ _ _ _ _ one_ne_zero]
  ring

example : HasDerivAt (fun t : ℝ => t + 2 - (1 * 2 - 0 * 0) / 1) 1 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).add_const (2 : ℝ)).sub_const 2)
  norm_num at h ⊢
  exact h

end Coelestis.ParticlePhysics
