import Coelestis.ParticlePhysics.PionWeylTrace

/-! Witnesses and known answers. -/

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

example : (8 : ℂ) ^ 2 * Matrix.trace (pionWeylBlock 5 0 3 0 * pionWeylBlock 3 0 (-3) 0) = 768 := by
  convert pion_weyl_helicity 8 4 5 3 0 3 0 (by norm_num) (by norm_num) (by norm_num) using 1
  <;> norm_num

example : Matrix.trace (pionWeylBlock 1 0 0 1 * pionWeylBlock 1 0 0 (-1)) = 0 := by
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pionWeylBlock]

end Coelestis.ParticlePhysics
