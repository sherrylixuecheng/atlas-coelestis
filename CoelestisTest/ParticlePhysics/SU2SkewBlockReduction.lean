import Coelestis.ParticlePhysics.SU2SkewBlockReduction

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

open Matrix
open scoped Matrix

example : (!![0, 3; -3, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -(!![0, 3; -3, 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

example : (!![0, 3; -3, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 9 := by
  norm_num [Matrix.det_fin_two]

end Coelestis.ParticlePhysics
