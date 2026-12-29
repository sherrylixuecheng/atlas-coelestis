import Coelestis.Electromagnetism.GroundedImageSurfaceChargeAssembly
import Mathlib.Tactic

/-! # EL-18 · The unit sphere with a unit charge two radii from its center -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private noncomputable def axis : 𝔼 := EuclideanSpace.single 0 1

/-- The point facing the source has surface charge density −3/(4π).
The total induced charge is −1/2. -/
example :
    groundedImageSurfaceCharge (groundedSpherePotential 0 1 1 ((2 : ℝ) • axis)) axis axis =
      -3 / (4 * Real.pi) ∧
    groundedSphereInducedCharge (0 : 𝔼) 1 1 ((2 : ℝ) • axis) = -1 / 2 := by
  have hAxis : ‖axis‖ = 1 := by simp [axis, PiLp.norm_single]
  have hSource : dist ((2 : ℝ) • axis) (0 : 𝔼) = 2 := by
    simp [dist_eq_norm, norm_smul, Real.norm_eq_abs, hAxis]
  have hExterior : (1 : ℝ) < dist ((2 : ℝ) • axis) (0 : 𝔼) := by rw [hSource]; norm_num
  have hNearest : dist axis ((2 : ℝ) • axis) = 1 := by
    have hVector : axis - (2 : ℝ) • axis = -axis := by rw [two_smul]; abel
    rw [dist_eq_norm, hVector, norm_neg, hAxis]
  constructor
  · have h := grounded_sphere_image_surface_charge (0 : 𝔼) 1 1 ((2 : ℝ) • axis) axis
      one_pos hExterior hAxis
    simp only [zero_add, one_smul, hSource, hNearest, one_pow, mul_one] at h
    norm_num at h
    exact h
  · have h := (grounded_sphere_image_total_surface_charge (0 : 𝔼) 1 1 ((2 : ℝ) • axis)
      one_pos hExterior).2
    norm_num [hSource] at h
    simpa only [neg_div] using h

end Coelestis.Electromagnetism
