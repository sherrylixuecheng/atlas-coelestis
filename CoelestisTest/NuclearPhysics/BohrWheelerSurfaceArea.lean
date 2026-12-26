import Coelestis.NuclearPhysics.BohrWheelerSurfaceArea

/-!
# Tests for NP-16 · Surface-energy coefficient of the quadrupole deformation

* Known answers: `P₂(1) = 1`, `P₂(0) = -1/2`; the area of the sphere of radius `R₀` is
  `4πR₀²`; the undeformed shape encloses `4πR₀³/3`.
* Witness: the volume-preserving scale `λ(α) = (1 + 3α²/5 + 2α³/35)^(-1/3)` is positive and
  satisfies the incompressibility hypothesis for `|α| < 1/2`, so the coefficient theorem applies
  to an actual family of shapes.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics.BohrWheelerSurfaceAreaTest

open Real Filter Coelestis.NuclearPhysics
open scoped Topology

example : legendreP2 1 = 1 := by norm_num [legendreP2]

example : legendreP2 0 = -1 / 2 := by norm_num [legendreP2]

/-- The sphere has area `4πR₀²`. -/
example (R₀ : ℝ) (hR₀ : 0 < R₀) : axisymmetricArea (fun _ => R₀) = 4 * π * R₀ ^ 2 := by
  simp only [axisymmetricArea, deriv_const']
  have h : ∫ θ in (0 : ℝ)..π, R₀ * √(R₀ ^ 2 + 0 ^ 2) * sin θ = R₀ ^ 2 * 2 := by
    rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
    rw [show R₀ ^ 2 + (0 : ℝ) ^ 2 = R₀ ^ 2 by ring, Real.sqrt_sq hR₀.le]
    ring
  rw [h]; ring

example (R₀ : ℝ) : axisymmetricVolume (quadrupoleShape R₀ 1 0) = 4 * π / 3 * R₀ ^ 3 := by
  rw [axisymmetricVolume_quadrupoleShape]; ring

/-- The volume-preserving scale factor. -/
noncomputable def volumeScale (α : ℝ) : ℝ :=
  (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3) ^ (-(1 / 3 : ℝ))

theorem volumeFactor_pos (α : ℝ) (hα : |α| < 1 / 2) : 0 < 1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3 := by
  have h3 : |α ^ 3| ≤ 1 / 8 := by
    rw [abs_pow]
    have : |α| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg α) hα.le 3
    linarith
  nlinarith [neg_abs_le (α ^ 3), sq_nonneg α]

theorem volumeScale_spec (R₀ α : ℝ) (hα : |α| < 1 / 2) : 0 < volumeScale α ∧
    axisymmetricVolume (quadrupoleShape R₀ (volumeScale α) α) = 4 * π / 3 * R₀ ^ 3 := by
  have hs := volumeFactor_pos α hα
  refine ⟨Real.rpow_pos_of_pos hs _, ?_⟩
  rw [axisymmetricVolume_quadrupoleShape]
  have hcube : volumeScale α ^ 3 * (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3) = 1 := by
    have h1 : volumeScale α ^ 3 = (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3)⁻¹ := by
      rw [volumeScale, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
        show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [h1, inv_mul_cancel₀ hs.ne']
  calc 4 * π / 3 * (R₀ * volumeScale α) ^ 3 * (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3)
      = 4 * π / 3 * R₀ ^ 3 * (volumeScale α ^ 3 * (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3)) := by
        ring
    _ = 4 * π / 3 * R₀ ^ 3 := by rw [hcube, mul_one]

/-- The coefficient theorem applied to the incompressible family `λ(α)`, `R₀ = 1`. -/
example : Tendsto (fun α => (axisymmetricArea (quadrupoleShape 1 (volumeScale α) α) -
      4 * π * 1 ^ 2) / α ^ 2) (𝓝[≠] 0) (𝓝 (2 / 5 * (4 * π * 1 ^ 2))) :=
  bohrWheeler_quadrupole_area_coefficient 1 one_pos volumeScale
    (fun α hα => volumeScale_spec 1 α hα)

end Coelestis.NuclearPhysics.BohrWheelerSurfaceAreaTest
