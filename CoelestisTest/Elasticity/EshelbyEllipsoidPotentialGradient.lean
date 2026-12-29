import CoelestisStatements.Elasticity.EshelbyEllipsoidPotentialGradient

/-! # EA-76 · Sphere exterior and the unit-sphere boundary -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

private def unitAxes : Fin 3 → ℝ := fun _ => 1

private def axisPoint : Fin 3 → ℝ := ![1, 0, 0]

private theorem unitAxes_pos : ∀ i, 0 < unitAxes i := fun _ => zero_lt_one

private theorem axisPoint_on_boundary : eshelbyConfocalLevel unitAxes axisPoint 0 = 1 := by
  norm_num [eshelbyConfocalLevel, unitAxes, axisPoint, Fin.sum_univ_three]

example :
    fderiv ℝ (eshelbyEllipsoidConfocalPotential unitAxes) axisPoint =
      fderiv ℝ (eshelbyInteriorConfocalPotential unitAxes) axisPoint :=
  (eshelby_ellipsoid_confocal_boundary_match unitAxes axisPoint unitAxes_pos
    axisPoint_on_boundary).2.1

example :
    fderiv ℝ (eshelbyEllipsoidConfocalPotential unitAxes) axisPoint axisPoint = -(1 / 3 : ℝ) := by
  have hCutoff := (eshelby_confocal_parameter_continuousAt_of_level_le_one
    unitAxes axisPoint unitAxes_pos axisPoint_on_boundary.le).1
  rw [(eshelby_ellipsoid_confocal_hasFDerivAt unitAxes axisPoint unitAxes_pos).fderiv, hCutoff]
  have hFactor : (∫ s in Ioi (0 : ℝ), eshelbyConfocalKernel unitAxes 0 s) = 1 / 3 :=
    eshelby_ellipsoid_shape_sphere 1 zero_lt_one 0
  simp [eshelbyConfocalTailGradient, axisPoint, Fin.sum_univ_three, hFactor]

example : eshelbyExteriorConfocalParameter unitAxes (![2, 0, 0] : Fin 3 → ℝ) = 3 := by
  have hExt : 1 < eshelbyConfocalLevel unitAxes (![2, 0, 0] : Fin 3 → ℝ) 0 := by
    norm_num [eshelbyConfocalLevel, unitAxes, Fin.sum_univ_three]
  have h := (eshelby_exterior_confocal_parameter_unique unitAxes ![2, 0, 0]
    unitAxes_pos hExt).2.2 (3 : ℝ) (by norm_num)
  exact (h (by norm_num [eshelbyConfocalLevel, unitAxes, Fin.sum_univ_three])).symm

end Coelestis.Elasticity
