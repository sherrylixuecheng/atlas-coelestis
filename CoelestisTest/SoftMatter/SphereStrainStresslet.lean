import Coelestis.SoftMatter.SphereStrainStresslet

open Coelestis.SoftMatter

example : HasDerivAt (sphereStrainRay 1 2 1 1) 5 1 := by
  convert (sphere_strain_traction 1 1 2 1 1 (by norm_num)).2.1 using 1 <;> norm_num

example :
    (∫ _φ : ℝ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      (5 / 2 : ℝ) * Real.sin θ^3) = 20 * Real.pi / 3 := by
  simpa using sphere_strain_shear_stresslet 1 1 1
