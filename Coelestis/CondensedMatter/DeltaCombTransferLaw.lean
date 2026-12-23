import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# CD-03 extension: delta point-interaction transfer law

A delta interaction of dimensionless strength `g` is represented on the state
`(ψ, ψ')` by continuity of `ψ` and the derivative jump `ψ'⁺ = ψ'⁻ + g ψ`.
This file formalizes the resulting 2-by-2 transfer matrix and its action and
unimodularity. It does not derive the jump from a distributional
Schrödinger equation, nor does it prove a band or gap statement.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

open Matrix

/-- Transfer matrix for the point interaction `ψ'⁺ - ψ'⁻ = g ψ`. -/
noncomputable def deltaPointTransfer (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; g, 1]

/-- The point-interaction matrix sends `(ψ, ψ')` to `(ψ, ψ' + g ψ)`. -/
theorem deltaPointTransfer_mulVec (g ψ dψ : ℝ) :
    deltaPointTransfer g *ᵥ ![ψ, dψ] = (![ψ, dψ + g * ψ] : Fin 2 → ℝ) := by
  ext i
  fin_cases i <;> simp [deltaPointTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The point-interaction transfer matrix is unimodular. -/
theorem deltaPointTransfer_det (g : ℝ) :
    (deltaPointTransfer g).det = 1 := by
  simp [deltaPointTransfer, Matrix.det_fin_two_of]

end Coelestis.CondensedMatter
