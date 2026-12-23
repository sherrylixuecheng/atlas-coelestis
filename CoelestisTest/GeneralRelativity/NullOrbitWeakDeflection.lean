import Coelestis.GeneralRelativity.NullOrbitWeakDeflection

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

example : nullOrbitFirstCorrection (Real.pi / 2) = 2 := by
  have h : 2 * (Real.pi / 2) = Real.pi := by ring
  norm_num [nullOrbitFirstCorrection, h]

example : firstOrderNullExitCos 0 = 0 := by simp [firstOrderNullExitCos]

example : Real.cos (Real.arccos (firstOrderNullExitCos (1 / 4))) +
    (1 / 4) * nullOrbitFirstCorrection (Real.arccos (firstOrderNullExitCos (1 / 4))) = 0 :=
  schwarzschild_first_order_profile_at_exit (by norm_num)

end Coelestis.GeneralRelativity

namespace Coelestis.GeneralRelativity
example {β θ θE α : ℝ} (hDeflect : α * θ = θE ^ 2) (hGeom : β = θ - α) :
    pointLensEquation β θ θE := point_lens_equation_of_deflection_geometry hDeflect hGeom
example : pointLensImagePlus 0 2 = 2 ∧ pointLensImageMinus 0 2 = -2 :=
  point_lens_einstein_ring_pair (by norm_num)
end Coelestis.GeneralRelativity
