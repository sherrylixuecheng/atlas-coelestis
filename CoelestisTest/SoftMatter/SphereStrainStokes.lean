import Coelestis.SoftMatter.SphereStrainStokes

open Coelestis.SoftMatter

example : sphereStrainA 1 1 = 0 ∧ sphereStrainB 1 1 = 0 :=
  ⟨(sphere_strain_no_slip 1 1 1 1 1 (by norm_num) (by norm_num)).1,
    (sphere_strain_no_slip 1 1 1 1 1 (by norm_num) (by norm_num)).2.1⟩

example : deriv (sphereStrainA 1) 2 / 2 + 2 * deriv (sphereStrainB 1) 2 +
    5 * sphereStrainB 1 2 = 0 :=
  (sphere_strain_radial_stokes 1 2 (by norm_num)).1
