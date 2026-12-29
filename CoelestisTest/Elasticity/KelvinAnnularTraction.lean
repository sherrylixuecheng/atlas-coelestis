import Coelestis.Elasticity.KelvinAnnularTraction

/-!
# EA-21 · Radial work on the unit-width annulus

For μ = 1, λ = ν = 0, unit force components, and the identity radial test,
the first traction component contributes −1 between radii 1 and 2.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.Elasticity

example : (∫ x in (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) ⁻¹' Ioo (1 : ℝ) 2,
    kelvinRadialTraction 1 0 0 (fun _ => 1) x 0) = -1 := by
  have h := kelvin_annular_radial_work 1 0 0 1 2 (fun _ => 1)
    one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
    (fun r => r) (fun _ => 1) continuous_id.continuousOn continuous_const
    (fun r _ => hasDerivAt_id r) 0
  norm_num at h
  exact h

end Coelestis.Elasticity
