import Coelestis.Electromagnetism.GroundedImagePlaneTotalChargeAssembly

/-! # EL-18 · Unit charge at unit height above the grounded plane -/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private noncomputable def unitSource : 𝔼 := EuclideanSpace.single 0 1

/-- At unit height the total induced charge of the actual density is `-1`. -/
example :
    let σ : 𝔼 → ℝ := fun x =>
      groundedImageSurfaceCharge (groundedPlanePotential 0 1 unitSource) x
        (EuclideanSpace.single 0 1)
    Integrable σ (groundedPlaneArea 0) ∧ (∫ x, σ x ∂groundedPlaneArea 0) = -1 := by
  apply grounded_plane_image_total_surface_charge
  simp [unitSource]

/-- The nearest point has the Gaussian surface density `-1 / (2π)`. -/
example :
    groundedImageSurfaceCharge (groundedPlanePotential 0 1 unitSource) (0 : 𝔼)
      (EuclideanSpace.single 0 1) = -1 / (2 * Real.pi) := by
  have hh : 0 < unitSource 0 := by simp [unitSource]
  have hd : dist (0 : 𝔼) unitSource = 1 := by
    simp [dist_eq_norm, unitSource, PiLp.norm_single]
  rw [grounded_plane_image_surface_charge 0 1 (by simp) hh, hd]
  simp [unitSource]

end Coelestis.Electromagnetism
