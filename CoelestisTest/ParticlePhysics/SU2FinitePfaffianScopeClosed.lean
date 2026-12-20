import Coelestis.ParticlePhysics.SU2FinitePfaffianScopeClosed

set_option autoImplicit false
open Matrix
namespace Coelestis.ParticlePhysics

example : su2PfaffianFour (su2FourModeMatrix 2 1 3 4 5 7) = 4 := by norm_num [su2PfaffianFour, su2FourModeMatrix]

example : su2_pfaffian_crossing_parity (fun _ => false) (fun _ => 1)
    (by intro k; simp) 3 = by norm_num

example : ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ su2FourModeMatrix 2 1 3 4 5 13 *ᵥ v = 0 := by
  refine ⟨![2, -7 / 2, 1, 0], ?_, ?_⟩
  · intro h
    have := congrFun h (2 : Fin 4)
    norm_num at this
  · norm_num [su2FourModeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end Coelestis.ParticlePhysics
