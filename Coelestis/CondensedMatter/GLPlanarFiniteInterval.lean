import Coelestis.CondensedMatter.GLPlanarInterfaceIntegral

/-! CD-95 finite-interval planar energy assembly. -/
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
  exact glPlanar_matched_firstOrder_energy κ l r f df A dA hF hA hdf hdA hBoundary hFirst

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
  rw [gl_planar_finite_interval_firstOrder_energy κ l r f df A dA hF hA hdf hdA hBoundary hFirst]
  exact mul_nonneg hCoeff (intervalIntegral.integral_nonneg_of_ae hInterval (by
    filter_upwards [] with x
    exact sq_nonneg _))

end Coelestis.CondensedMatter
