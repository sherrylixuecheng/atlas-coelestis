import Coelestis.Elasticity.EshelbyEllipsoidExteriorCoordinate

/-! A nonspherical triaxial axis point has the known positive cutoff and
a nonzero confocal derivative along the principal axis. -/

set_option autoImplicit false

namespace CoelestisTest.Elasticity

open Coelestis.Elasticity

private noncomputable def axes : Fin 3 → ℝ := ![3, 2, 1]
private noncomputable def point : Fin 3 → ℝ := ![5, 0, 0]
private noncomputable def axis : Fin 3 → ℝ := ![1, 0, 0]

private theorem axes_pos : ∀ i, 0 < axes i := by
  intro i
  fin_cases i <;> norm_num [axes]

private theorem point_ext : 1 < eshelbyConfocalLevel axes point 0 := by
  norm_num [eshelbyConfocalLevel, axes, point, Fin.sum_univ_three]

private theorem point_parameter : eshelbyExteriorConfocalParameter axes point = 16 := by
  symm
  apply (eshelby_exterior_confocal_parameter_unique axes point axes_pos point_ext).2.2
  · norm_num
  · norm_num [eshelbyConfocalLevel, axes, point, Fin.sum_univ_three]

example : eshelbyExteriorConfocalParameter axes point = 16 ∧
    fderiv ℝ (eshelbyExteriorConfocalParameter axes) point axis = 10 := by
  refine ⟨point_parameter, ?_⟩
  have hD := (eshelby_exterior_confocal_parameter_hasFDerivAt axes point axes_pos point_ext).fderiv
  rw [hD, point_parameter]
  norm_num [axes, point, axis, Fin.sum_univ_three, smul_apply, add_apply,
    smul_eq_mul]

example : eshelbyExteriorConfocalParameter axes ![3, 0, 0] = 0 := by
  apply (eshelby_confocal_parameter_continuousAt_of_level_le_one axes _ axes_pos ?_).1
  norm_num [eshelbyConfocalLevel, axes, Fin.sum_univ_three]

end CoelestisTest.Elasticity
