import CoelestisStatements.CondensedMatter.GLPlanarInterfaceIntegral

/-!
# CD-20 · Sign of the whole-line energy of a planar competitor

The Bogomolny endpoint correction tends to zero along symmetric
intervals. With nonnegative gradient coefficient every limiting
energy is nonnegative. If that coefficient is positive and the two
amplitude limits differ, a fixed finite interval has positive
gradient energy. This gives a strict lower bound for the energy
of each such competitor. The result does not assert a strictly
positive infimum over all competitors.
-/

set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology

namespace Coelestis.CondensedMatter

private theorem gl_planar_competitor_lower (κ E g : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x) (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA)
    (hBoundaryLeft : Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0))
    (hBoundaryRight : Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
      glPlanarDensity κ (f x) (df x) (A x) (dA x)) atTop (𝓝 E))
    (hκ : 0 ≤ (κ ^ 2)⁻¹ - 2)
    (hg : ∀ᶠ n : ℕ in atTop, g ≤ ∫ x in -(n : ℝ)..(n : ℝ), df x ^ 2) :
    ((κ ^ 2)⁻¹ - 2) * g ≤ E := by
  sorry

theorem gl_planar_competitor_nonneg (κ E : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x) (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA)
    (hBoundaryLeft : Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0))
    (hBoundaryRight : Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
      glPlanarDensity κ (f x) (df x) (A x) (dA x)) atTop (𝓝 E))
    (hκ : 0 ≤ (κ ^ 2)⁻¹ - 2) :
    0 ≤ E := by
  sorry

theorem gl_planar_competitor_pos (κ E : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x) (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA)
    (hLeft : Tendsto f atBot (𝓝 1)) (hRight : Tendsto f atTop (𝓝 0))
    (hBoundaryLeft : Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0))
    (hBoundaryRight : Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
      glPlanarDensity κ (f x) (df x) (A x) (dA x)) atTop (𝓝 E))
    (hκ : 0 < (κ ^ 2)⁻¹ - 2) :
    0 < E := by
  sorry

end Coelestis.CondensedMatter
