import Coelestis.Electromagnetism.CoulombCenteredSphereFlux

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory
open scoped RealInnerProductSpace

example : (3 : ℝ) ^ 2 * (2 / (4 * Real.pi * (3 : ℝ) ^ 2)) = 2 / (4 * Real.pi) := by
  have hp := Real.pi_ne_zero
  field_simp

/-- EL-47 applied to charge `q = 2`, permittivity `ε = 1/2` and radius `R = 3`:
the flux through the sphere is `q / ε = 4`, independent of the radius. -/
example :
    (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (3 : ℝ) ^ 2 * ⟪((2 : ℝ) / (4 * Real.pi * (1 / 2) * ‖(3 : ℝ) • n.val‖ ^ 3)) •
        ((3 : ℝ) • n.val), n.val⟫
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = 4 :=
  (coulomb_centered_sphere_flux 2 (1 / 2) 3 (by norm_num) (by norm_num)).trans (by norm_num)

end Coelestis.Electromagnetism
