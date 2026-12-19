import Coelestis.ContinuumMechanics.HelmholtzMaterialFlux
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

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

end Coelestis.ContinuumMechanics
