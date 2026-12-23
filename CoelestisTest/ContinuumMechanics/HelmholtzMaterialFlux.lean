import Coelestis.ContinuumMechanics.HelmholtzMaterialFlux

/-!
# FL-42 · Tests for vorticity flux through an advected patch

* Non-vacuity: a unit shear has determinant 1, so it is isochoric; it advects the identity
  patch and preserves the flux density and the flux over a one-point parameter domain.
* Non-vacuity of the vortex-tube statement: a tube with cap flux densities 2 and zero
  side flux satisfies the balance.
* Known answers: the shear determinant is 1, and the cap strength of that tube is 2.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open MeasureTheory

private def unitShear : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; 0, 1, 0; 0, 0, 1]

private theorem unitShear_det : unitShear.det = 1 := by
  norm_num [unitShear, Matrix.det_fin_three]

-- The shear moves the second tangent of the identity patch but preserves flux.
example : (unitShear * (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 1 := by
  simpa using helmholtz_material_flux_density unitShear 1 unitShear_det

example :
    (∫ q : Unit, (fun _ : Unit => unitShear.det) q ∂Measure.dirac ()) =
      ∫ q : Unit, (fun _ : Unit => (1 : Matrix (Fin 3) (Fin 3) ℝ).det) q ∂Measure.dirac () := by
  exact (helmholtz_material_flux (Measure.dirac ())
    (fun _ => unitShear) (fun _ => 1) (fun _ => unitShear)
    (ae_of_all _ (fun _ => unitShear_det))
    (ae_of_all _ (fun _ => (mul_one _).symm)) (integrable_const _)).2

/-- A vortex tube on a one-point parameter domain with cap densities 2 and no side flux. -/
private noncomputable def uniformTube : VortexTubeFluxData (Measure.dirac ()) where
  bottom := fun _ => 2
  top := fun _ => 2
  side := fun _ => 0
  bottom_integrable := integrable_const _
  top_integrable := integrable_const _
  side_zero := by simp
  balance := by simp

example : (∫ q, uniformTube.top q ∂Measure.dirac ()) =
    ∫ q, uniformTube.bottom q ∂Measure.dirac () :=
  uniformTube.cross_section_strength_eq

/-- Known answer: the cap strength of the uniform tube is 2. -/
example : (∫ q, uniformTube.top q ∂Measure.dirac ()) = 2 := by
  simp [uniformTube]

end Coelestis.ContinuumMechanics
