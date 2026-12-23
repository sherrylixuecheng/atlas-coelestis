import Coelestis.Elasticity.EshelbySphericalTransmission

set_option autoImplicit false
open Coelestis.Elasticity

private def shear : Fin 3 → Fin 3 → ℝ :=
  fun i j => if i = j then ![1, -1, 0] i else 0

private def pole : Fin 3 → ℝ := ![1, 0, 0]

private theorem pole_radius : eshelbyShearRadiusSq pole = 1 := by
  norm_num [eshelbyShearRadiusSq, Fin.sum_univ_three, pole]

example :
    eshelbyShearDisplacement shear (eshelbyShearSquaredProfile (2 / 9) (4 / 15) 3 5)
      (eshelbyShearSquaredProfile (2 / 3) (-2 / 3) 5 7) pole 0 = 22 / 45 := by
  norm_num [eshelbyShearDisplacement, eshelbyShearSquaredProfile,
    eshelbyShearRadiusSq, eshelbyShearQuadratic, eshelbyShearLinear, Fin.sum_univ_three, shear, pole]

private theorem shear_symm : ∀ i j, shear i j = shear j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [shear]

private theorem shear_trace : ∑ j, shear j j = 0 := by
  norm_num [Fin.sum_univ_three, shear]

/-- Non-vacuity with Lamé constants `λ = μ = 1`, the trace-free diagonal eigenstrain
`diag(1, -1, 0)` and the pole of the unit sphere. The matching theorem gives the
interior coefficient `A = 2(3λ+8μ)/(15(λ+2μ)) = 22/45` for the exterior profiles. -/
example :
    eshelbyShearDisplacement shear (eshelbyShearSquaredProfile (2 / 9) (4 / 15) 3 5)
      (eshelbyShearSquaredProfile (2 / 3) (-2 / 3) 5 7) pole 0 =
      22 / 45 * eshelbyShearLinear shear pole 0 := by
  obtain ⟨hDisp, -⟩ := eshelby_spherical_shear_cartesian_transmission 1 1 one_pos
    (by norm_num) shear shear_symm shear_trace pole pole_radius 0
  norm_num at hDisp ⊢
  linarith
