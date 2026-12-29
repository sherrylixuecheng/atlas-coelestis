import ContinuumMechanics.Elastostatics.Torsion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphConstruction

/-!
# EA-19 · Prandtl torque on a bounded smooth section

For a bounded open plane section with C¹ graph boundary, let the supplied C¹ stress function
`Φ` vanish on the boundary. Its Prandtl shear stresses are `∂₂ Φ` and `-∂₁ Φ`. Their torque,
in the product coordinates of the vendored definition, is twice the integral of `Φ`.

Apply directional Gauss–Green to `x₁ Φ` and `x₂ Φ`. The boundary fluxes vanish, and the product
rules identify the torque density. This result does not construct a stress function solving the
boundary-value problem or address the end conditions of the bar.
-/

set_option autoImplicit false

open MeasureTheory Set
open SobolevSpace.Boundary

namespace Coelestis.Elasticity

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "sectionCoords" => (MeasurableEquiv.trans
    (MeasurableEquiv.symm (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
    (MeasurableEquiv.finTwoArrow (α := ℝ)))

/-- A supplied Prandtl function of zero boundary trace has torque `2 ∫ Φ` on a bounded smooth
plane section. -/
theorem prandtl_torque_smooth_section {Ω : Set E} (hOpen : IsOpen Ω)
    (hBounded : Bornology.IsBounded Ω) (hGraph : HasC1GraphBoundary Ω)
    (Φ : E → ℝ) (hΦ : ContDiff ℝ 1 Φ) (hZero : EqOn Φ 0 (frontier Ω)) :
    ContinuumMechanics.Torsion.torque
      (fun x => fderiv ℝ Φ (MeasurableEquiv.symm sectionCoords (x 0, x 1)) (EuclideanSpace.single 1 1))
      (fun x => -fderiv ℝ Φ (MeasurableEquiv.symm sectionCoords (x 0, x 1)) (EuclideanSpace.single 0 1))
      (sectionCoords '' Ω) = 2 * ∫ x in Ω, Φ x := by
  sorry

end Coelestis.Elasticity
