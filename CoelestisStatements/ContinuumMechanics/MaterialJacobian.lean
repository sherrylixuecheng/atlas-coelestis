import Mathlib

/-!
# Material Jacobian identity in arbitrary finite dimension (FL-25)

Suppose the entries of the deformation gradient F are differentiable
along a material path and satisfy F′ = L F. Differentiate the Leibniz
determinant, collect column replacements and use row multilinearity
through transposition. The determinant derivative is tr(L) det(F) even
for a singular matrix. The local gradient evolution is supplied. The
change of variables and differentiation of a moving-volume integral
require additional flow hypotheses.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Matrix
open scoped BigOperators Matrix

/-- Differentiation of the determinant replaces one column at a time. -/
theorem material_det_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) (t : ℝ)
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) (G i j) t) :
    HasDerivAt (fun s => (F s).det)
      (∑ j, ((F t).updateCol j (fun i => G i j)).det) t := by
  sorry

/-- Jacobi's evolution identity for a material deformation gradient. -/
theorem material_jacobian_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℝ) (L : Matrix ι ι ℝ) (t : ℝ)
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) ((L * F t) i j) t) :
    HasDerivAt (fun s => (F s).det) (L.trace * (F t).det) t := by
  sorry

end Coelestis.ContinuumMechanics
