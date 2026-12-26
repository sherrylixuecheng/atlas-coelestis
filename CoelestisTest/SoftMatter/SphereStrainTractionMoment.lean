import Coelestis.SoftMatter.SphereStrainTractionMoment

/-!
# Tests for PS-17 · the Einstein stresslet integrand from the sphere's boundary traction

* Known answers: at the equator in the shear plane (`θ = π/2`, `φ = 0`) the traction moment
  density of a unit sphere at unit viscosity and rate is `5/2`; at the pole (`θ = 0`) it is `0`;
  the traction component for `w = 1`, `q = 0` is `5` (unit sphere, unit viscosity).
* Non-vacuity: the Einstein slope from the traction moment holds for a unit sphere at unit
  viscosity and rate, and the computed stresslet is `20π/3`.
-/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter.SphereStrainTractionMoment

open Coelestis.SoftMatter

/-- Known answer: traction component `5 η w` for a unit sphere, `η = w = 1`, `q = n_i = 0`. -/
example : sphereStrainTractionComponent 1 1 1 0 0 = 5 := by
  rw [show sphereStrainTractionComponent 1 1 1 0 0 = 1 * deriv (sphereStrainRay 1 1 0 0) 1 -
      (-5 * 1 * 0) * 0 from rfl, (sphere_strain_traction 1 1 1 0 0 one_pos).2.1.deriv]
  norm_num

/-- Known answer: the moment density at the equator in the shear plane. -/
example : shearStressletIntegrand 1 1 1 (Real.pi / 2) 0 = 5 / 2 := by
  rw [shearStressletIntegrand_eq 1 1 1 (Real.pi / 2) 0 one_pos, Real.sin_pi_div_two]
  norm_num

/-- Known answer: the moment density vanishes at the pole. -/
example : shearStressletIntegrand 1 1 1 0 0 = 0 := by
  rw [shearStressletIntegrand_eq 1 1 1 0 0 one_pos, Real.sin_zero]
  norm_num

/-- The stresslet of a unit sphere at unit viscosity and rate is `20π/3`. -/
example : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
    shearStressletIntegrand 1 1 1 θ φ) = 20 * Real.pi / 3 := by
  rw [shear_stresslet_of_traction 1 1 1 one_pos]
  ring

/-- Non-vacuity of the Einstein slope from the traction moment. -/
example : HasDerivAt
    (fun fraction : ℝ => (2 * 1 * 1 + (fraction / (4 * Real.pi * 1 ^ 3 / 3)) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        shearStressletIntegrand 1 1 1 θ φ)) / (2 * 1))
    (5 * 1 / 2) 0 :=
  einstein_viscosity_of_traction_moment 1 1 1 one_pos one_ne_zero

end CoelestisTest.SoftMatter.SphereStrainTractionMoment
