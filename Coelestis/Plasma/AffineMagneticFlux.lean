import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Magnetic flux under an affine deformation (PL-26)

Let the columns of the reference frame be the uniform magnetic field and two
edge vectors of a reference parallelogram. Its signed flux is their scalar
triple product. Under an affine deformation with linear part F, the Cauchy
magnetic field is F B / det F and the two material edges become F a and F b.
The flux of this prescribed push-forward equals the reference flux by determinant
multiplicativity. The induction equation and general moving surfaces are outside
this statement.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- The deformed flux frame, with the first column scaled by the reciprocal Jacobian. -/
noncomputable def affineFluxFrame (F M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let N := F * M
  N.updateCol 0 (F.det⁻¹ • fun i => N i 0)

/-- Signed flux is invariant under the affine Cauchy push-forward. -/
theorem affineFluxFrame_det (F M : Matrix (Fin 3) (Fin 3) ℝ) (hF : F.det ≠ 0) :
    (affineFluxFrame F M).det = M.det := by
  rw [affineFluxFrame, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, Matrix.det_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hF, one_mul]

end Coelestis.Plasma
