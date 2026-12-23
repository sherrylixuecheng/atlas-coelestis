import CoelestisStatements.CondensedMatter.HaldaneDiracConeFlux

/-! CD-14 two-valley half-flux limit. The two nonzero masses and the radial
continuum convention are explicit. Lattice Berry integrals are outside scope. -/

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
  sorry

theorem dirac_two_valley_opposite_mass_half_flux (m₁ m₂ : ℝ)
    (h₁ : 0 < m₁) (h₂ : m₂ < 0) :
    m₁ / (2 * |m₁|) - m₂ / (2 * |m₂|) = 1 := by
  sorry

end Coelestis.CondensedMatter
