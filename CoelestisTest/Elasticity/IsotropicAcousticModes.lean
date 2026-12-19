import Coelestis.Elasticity.IsotropicAcousticModes

set_option autoImplicit false

namespace Coelestis.Elasticity

open Matrix

example : isotropicAcousticAction 3 2 (![1, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] =
    (![7, 0, 0] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> norm_num [isotropicAcousticAction, dotProduct, Fin.sum_univ_succ]

example : isotropicAcousticAction 3 2 (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] =
    (![0, 2, 0] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> norm_num [isotropicAcousticAction, dotProduct, Fin.sum_univ_succ]

example : (1 : ℝ) = Real.sqrt ((3 + 2 * 2) / 2) ∨ 1 = Real.sqrt (2 / 2) := by
  apply isotropic_acoustic_speed 3 2 (by norm_num) (by norm_num)
    (n := ![1, 0, 0]) (u := ![0, 1, 0])
  · norm_num [dotProduct, Fin.sum_univ_succ]
  · intro h
    have h1 := congrFun h (1 : Fin 3)
    norm_num at h1
  · ext i
    fin_cases i <;> norm_num [isotropicAcousticAction, dotProduct, Fin.sum_univ_succ,
      Pi.smul_apply]

end Coelestis.Elasticity
