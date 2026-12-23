import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Shared matrix identities

Small matrix lemmas reused by finite-dimensional physical models.
-/

set_option autoImplicit false

namespace CoelestisShared.Matrix

open _root_.Matrix

/-- A kernel equation for `E • 1 - A` is equivalent to the eigenvector equation for `A`. -/
theorem mulVec_eq_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (E : ℝ) (v : Fin 2 → ℝ) :
    (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) *ᵥ v = 0 ↔ A *ᵥ v = E • v := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

end CoelestisShared.Matrix
