import CoelestisStatements.CondensedMatter.GLPlanarInterfaceIntegral

/-!
# CD-94 · Finite-interval planar Ginzburg–Landau energy

For a one-dimensional planar profile on a finite interval `[l,r]`, with C¹
order parameter `f` and magnetic potential `A`, the integrated Bogomolny
identity applies.  If both first-order critical equations hold and the
endpoint values of `A f²` match, the Gibbs energy is exactly
`(κ⁻² - 2) ∫ (f')²`.  Under the explicit coefficient assumption
`0 ≤ κ⁻² - 2`, this energy is nonnegative.  This is a finite-interval,
one-dimensional statement only.  It does not assert a whole-line profile,
interface existence, or the sign of a superconducting surface tension.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

 theorem gl_planar_finite_interval_firstOrder_energy
    (κ l r : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x)
    (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA)
    (hBoundary : A r * f r ^ 2 = A l * f l ^ 2)
    (hFirst : ∀ x ∈ Set.uIcc l r,
      dA x = (1 - f x ^ 2) / Real.sqrt 2 ∧
      Real.sqrt 2 * df x + A x * f x = 0) :
    (∫ x in l..r, glPlanarDensity κ (f x) (df x) (A x) (dA x)) =
      ((κ ^ 2)⁻¹ - 2) * (∫ x in l..r, df x ^ 2) := by
  sorry

 theorem gl_planar_finite_interval_energy_nonneg
    (κ l r : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x)
    (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA)
    (hBoundary : A r * f r ^ 2 = A l * f l ^ 2)
    (hInterval : l ≤ r)
    (hFirst : ∀ x ∈ Set.uIcc l r,
      dA x = (1 - f x ^ 2) / Real.sqrt 2 ∧
      Real.sqrt 2 * df x + A x * f x = 0)
    (hCoeff : 0 ≤ (κ ^ 2)⁻¹ - 2) :
    0 ≤ ∫ x in l..r, glPlanarDensity κ (f x) (df x) (A x) (dA x) := by
  sorry

end Coelestis.CondensedMatter
