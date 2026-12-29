import CoelestisStatements.Elasticity.EshelbyEllipsoidExteriorHarmonic

/-! # EA-77 · A unit-sphere exterior witness and its axial Hessian -/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Elasticity

private def unitAxes : Fin 3 → ℝ := fun _ => 1

private def offSphere : Fin 3 → ℝ := ![2, 0, 0]

private theorem unitAxes_pos : ∀ i, 0 < unitAxes i := fun _ => zero_lt_one

private theorem offSphere_ext : 1 < eshelbyConfocalLevel unitAxes offSphere 0 := by
  norm_num [eshelbyConfocalLevel, unitAxes, offSphere, Fin.sum_univ_three]

private theorem offSphere_cutoff : eshelbyExteriorConfocalParameter unitAxes offSphere = 3 := by
  apply ((eshelby_exterior_confocal_parameter_unique unitAxes offSphere unitAxes_pos
    offSphere_ext).2.2 3 (by norm_num) ?_).symm
  norm_num [eshelbyConfocalLevel, unitAxes, offSphere, Fin.sum_univ_three]

private theorem offSphere_weight : eshelbyConfocalWeight unitAxes 3 = 1 / 8 := by
  have hS : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  norm_num [eshelbyConfocalWeight, unitAxes, Fin.prod_univ_three, hS]

private theorem offSphere_tail :
    (∫ s in Ioi (3 : ℝ), eshelbyConfocalKernel unitAxes 0 s) = 1 / 24 := by
  have h := eshelby_confocal_tail_sum unitAxes unitAxes_pos 3 (by norm_num)
  rw [offSphere_weight, Fin.sum_univ_three] at h
  have hK (i : Fin 3) : eshelbyConfocalKernel unitAxes i = eshelbyConfocalKernel unitAxes 0 := by
    funext s
    rfl
  rw [hK 1, hK 2] at h
  linarith

example :
    fderiv ℝ (fderiv ℝ (eshelbyEllipsoidConfocalPotential unitAxes)) offSphere
      (Pi.single 0 1) (Pi.single 0 1) = 1 / 12 := by
  rw [eshelby_exterior_confocal_hessian unitAxes offSphere _ _ unitAxes_pos offSphere_ext]
  dsimp only
  rw [offSphere_cutoff, offSphere_weight]
  norm_num [unitAxes, offSphere, Fin.sum_univ_three, Pi.single_apply, offSphere_tail]

example :
    (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (eshelbyEllipsoidConfocalPotential unitAxes)) offSphere
      (Pi.single i 1) (Pi.single i 1)) = 0 :=
  (eshelby_exterior_confocal_harmonic unitAxes offSphere unitAxes_pos offSphere_ext).2

end Coelestis.Elasticity
