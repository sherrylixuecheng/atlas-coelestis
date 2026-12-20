import Coelestis.CondensedMatter.HaldaneTransitionForm

set_option autoImplicit false

namespace Coelestis.CondensedMatter

example : haldaneAngleX (0, 0) = 3 := by norm_num [haldaneAngleX]

example :
    let X := fun k => haldaneAngleX k / haldaneAngleRadius 0 1 k
    let Y := fun k => haldaneAngleY k / haldaneAngleRadius 0 1 k
    let Z := fun k => haldaneAngleZ 0 1 k / haldaneAngleRadius 0 1 k
    haldaneChartPotential (0, 0) X Y Z (0, 0) -
        haldaneChartPotential (0, 0) X (fun k => -Y k) (fun k => -Z k) (0, 0) = 0 := by
  have hOverlap : haldaneAngleX (0, 0) ≠ 0 :=
    by norm_num [haldaneAngleX]
  dsimp only
  rw [haldane_chart_connection_difference 0 1 (0, 0) (0, 0) (Or.inl hOverlap)]
  have hZero (f : ℝ × ℝ → ℝ) : haldanePartial (0, 0) f (0, 0) = 0 := by
    change fderiv ℝ f (0, 0) (0 : ℝ × ℝ) = 0
    exact map_zero _
  simp [hZero]

end Coelestis.CondensedMatter
