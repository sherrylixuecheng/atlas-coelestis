import Coelestis.SoftMatter.SphereStrainStresslet

set_option autoImplicit false

open Coelestis.SoftMatter

/-! Tests for PS-33: the straining-flow ray profile and its sphere traction. -/

/-- Known answer: at `a = 1, w = 2, q = 1, nᵢ = 1, r = 2` the ray profile is
`(2 - 1/16)·2 - (5/2)(1/4 - 1/16) = 109/32`. -/
example : sphereStrainRay 1 2 1 1 2 = 109 / 32 := by
  norm_num [sphereStrainRay]

/-- Known answer: far-field growth, `r = 3` with `a = 0` gives `r·w = 6`. -/
example : sphereStrainRay 0 2 1 1 3 = 6 := by
  norm_num [sphereStrainRay]

/-- Witness through the theorem at radius `a = 1`, viscosity `η = 3`:
no slip at the surface, the normal derivative `5(w - q nᵢ) = 5`, and the
traction component `5 η w = 30`. -/
example :
    sphereStrainRay 1 2 1 1 1 = 0 ∧
      HasDerivAt (sphereStrainRay 1 2 1 1) 5 1 ∧
      3 * deriv (sphereStrainRay 1 2 1 1) 1 - (-5 * 3 * 1) * 1 = 30 := by
  obtain ⟨h0, hD, hT⟩ := sphere_strain_traction 1 3 2 1 1 (by norm_num)
  refine ⟨h0, ?_, ?_⟩
  · convert hD using 1; norm_num
  · rw [hT]; norm_num

/-- Shear stresslet at `a = 1, η = 1, rate = 1`: `20π/3`. -/
example :
    (∫ _φ : ℝ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      (5 / 2 : ℝ) * Real.sin θ^3) = 20 * Real.pi / 3 := by
  simpa using sphere_strain_shear_stresslet 1 1 1
