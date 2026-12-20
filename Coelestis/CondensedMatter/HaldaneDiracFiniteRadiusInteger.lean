import Coelestis.CondensedMatter.HaldaneTwoValleyHalfFlux

set_option autoImplicit false
open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Coelestis.CondensedMatter

/-- The finite-radius two-valley flux assembly follows from the two-valley
half-flux limit and the opposite-mass sign calculation. -/
theorem haldane_finite_radius_dirac_integer
    (m₊ m₋ : ℝ) (h₊ : 0 < m₊) (h₋ : m₋ < 0) :
    Tendsto
      (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, diracConeRadialBerry m₊ r) -
          (∫ r in (0 : ℝ)..R, diracConeRadialBerry m₋ r))
      atTop (𝓝 (1 : ℝ)) := by
  have hlim := dirac_two_valley_half_flux_limit m₊ m₋ (ne_of_gt h₊) (ne_of_lt h₋)
  have hvalue := dirac_two_valley_opposite_mass_half_flux m₊ m₋ h₊ h₋
  rw [hvalue] at hlim
  exact hlim

end Coelestis.CondensedMatter
