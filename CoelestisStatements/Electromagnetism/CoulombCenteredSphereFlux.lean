import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Coulomb flux through a centered sphere (EL-47)

Pull the sphere of radius R back to the unit sphere, so its area element
is R² times the canonical sphere measure. The radial inverse-square field
has the same normal component at every direction, and its flux is q/ε₀.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory
open scoped RealInnerProductSpace

/-- The integral of the Coulomb normal field over a centered sphere equals q/ε₀. -/
theorem coulomb_centered_sphere_flux (q ε R : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      R ^ 2 * ⟪(q / (4 * Real.pi * ε * ‖R • n.val‖ ^ 3)) • (R • n.val), n.val⟫
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = q / ε := by
  sorry

end Coelestis.Electromagnetism
