import CoelestisStatements.CondensedMatter.GLPlanarBogomolny
import Mathlib

/-!
# Finite-interval Gibbs energy of a planar Ginzburg–Landau interface (CD-20)

Integrating the pointwise Bogomolny identity produces two nonnegative
square integrals, the coefficient κ⁻²−2 times the gradient integral, and
the explicit endpoint correction. Matched endpoint values of A f² give a
nonnegative Gibbs energy whenever κ⁻²−2 is nonnegative. A first-order
profile with matched endpoint values has exactly the gradient contribution.
This gives the interval energy identity without constructing a profile or
solving the whole-line variational problem.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- The integrated square identity includes the exact endpoint term. -/
theorem glPlanar_integrated_bogomolny (κ l r : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x) (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA) :
    let Q := fun x => (dA x - (1 - f x ^ 2) / Real.sqrt 2) ^ 2 +
      (Real.sqrt 2 * df x + A x * f x) ^ 2
    (∫ x in l..r, glPlanarDensity κ (f x) (df x) (A x) (dA x)) +
      Real.sqrt 2 * (A r * f r ^ 2 - A l * f l ^ 2) =
        (∫ x in l..r, Q x) + ((κ ^ 2)⁻¹ - 2) * (∫ x in l..r, df x ^ 2) := by
  sorry

/-- A matched-endpoint first-order profile has no integrated square residual. -/
theorem glPlanar_matched_firstOrder_energy (κ l r : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x) (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA)
    (hBoundary : A r * f r ^ 2 = A l * f l ^ 2)
    (hFirst : ∀ x ∈ Set.uIcc l r, dA x = (1 - f x ^ 2) / Real.sqrt 2 ∧
      Real.sqrt 2 * df x + A x * f x = 0) :
    (∫ x in l..r, glPlanarDensity κ (f x) (df x) (A x) (dA x)) =
      ((κ ^ 2)⁻¹ - 2) * (∫ x in l..r, df x ^ 2) := by
  sorry

end Coelestis.CondensedMatter
