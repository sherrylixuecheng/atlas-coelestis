import Coelestis.SoftMatter.MaierSaupeOblateExclusion

/-! PS-14. The cubic moment and a concrete positive versus negative field comparison. -/

set_option autoImplicit false
namespace Coelestis.SoftMatter

example : 0 < maierSaupePolarMoment 3 :=
  (maierSaupe_polar_odd_moment 1).2 (by decide)

example : (1 : ℝ) - Real.log (maierSaupeAngularZ 1) <
    1 - Real.log (maierSaupeAngularZ (-1)) := by
  simpa using maierSaupe_oblate_field_energy_gt 1 (-1) (by norm_num)

end Coelestis.SoftMatter
