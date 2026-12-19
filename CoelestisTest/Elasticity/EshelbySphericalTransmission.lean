import Coelestis.Elasticity.EshelbySphericalTransmission

set_option autoImplicit false
open Coelestis.Elasticity

private def shear : Fin 3 → Fin 3 → ℝ :=
  fun i j => if i = j then ![1, -1, 0] i else 0

private def pole : Fin 3 → ℝ := ![1, 0, 0]

example : eshelbyShearRadiusSq pole = 1 := by
  norm_num [eshelbyShearRadiusSq, Fin.sum_univ_three, pole]

example :
    eshelbyShearDisplacement shear (eshelbyShearSquaredProfile (2 / 9) (4 / 15) 3 5)
      (eshelbyShearSquaredProfile (2 / 3) (-2 / 3) 5 7) pole 0 = 22 / 45 := by
  norm_num [eshelbyShearDisplacement, eshelbyShearSquaredProfile,
    eshelbyShearRadiusSq, eshelbyShearQuadratic, eshelbyShearLinear, Fin.sum_univ_three, shear, pole]

example : ∀ i j, shear i j = shear j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [shear]
