import Coelestis.CondensedMatter.HaldaneDiracConeFlux

/-!
# CD-14 · Two-valley half-flux limit

The continuum Dirac calculation is applied to both valleys before any lattice
refinement is invoked.  Each nonzero mass contributes its signed half-flux,
and the oriented difference therefore has the corresponding difference of
half-signs.
-/

set_option autoImplicit false
open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Coelestis.CondensedMatter

theorem dirac_two_valley_half_flux_limit (m₁ m₂ : ℝ)
    (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) :
    Tendsto
      (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, diracConeRadialBerry m₁ r) -
          (∫ r in (0 : ℝ)..R, diracConeRadialBerry m₂ r))
      atTop (𝓝 (m₁ / (2 * |m₁|) - m₂ / (2 * |m₂|))) := by
  exact (dirac_cone_total_flux m₁ h₁).sub (dirac_cone_total_flux m₂ h₂)

theorem dirac_two_valley_opposite_mass_half_flux (m₁ m₂ : ℝ)
    (h₁ : 0 < m₁) (h₂ : m₂ < 0) :
    m₁ / (2 * |m₁|) - m₂ / (2 * |m₂|) = 1 := by
  rw [abs_of_pos h₁, abs_of_neg h₂]
  have hm₁ : m₁ ≠ 0 := ne_of_gt h₁
  have hm₂ : m₂ ≠ 0 := ne_of_lt h₂
  field_simp [hm₁, hm₂]
  ring

end Coelestis.CondensedMatter
