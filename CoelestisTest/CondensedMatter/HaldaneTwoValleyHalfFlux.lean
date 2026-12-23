import Coelestis.CondensedMatter.HaldaneTwoValleyHalfFlux

/-! CD-14 · Tests for the two-valley half-flux limit.

Opposite masses `m₁ = 1`, `m₂ = -1` satisfy every hypothesis of both theorems;
the oriented two-valley flux then tends to the integer `1`. -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace CoelestisTest.CondensedMatter

open Coelestis.CondensedMatter

/-- Non-vacuity: the two-valley limit with masses `1` and `-1`. -/
example :
    Tendsto
      (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, diracConeRadialBerry 1 r) -
          (∫ r in (0 : ℝ)..R, diracConeRadialBerry (-1) r))
      atTop (𝓝 ((1 : ℝ) / (2 * |(1 : ℝ)|) - (-1) / (2 * |(-1 : ℝ)|))) :=
  dirac_two_valley_half_flux_limit 1 (-1) one_ne_zero (by norm_num)

/-- Non-vacuity of the opposite-mass identity, combined with the limit:
the oriented flux difference tends to `1`. -/
example :
    Tendsto
      (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, diracConeRadialBerry 2 r) -
          (∫ r in (0 : ℝ)..R, diracConeRadialBerry (-3) r))
      atTop (𝓝 1) := by
  have hlim := dirac_two_valley_half_flux_limit 2 (-3) (by norm_num) (by norm_num)
  rwa [dirac_two_valley_opposite_mass_half_flux 2 (-3) (by norm_num) (by norm_num)] at hlim

/-- Known answer: equal-sign masses cancel, `1/2 - 1/2 = 0`. -/
example : (1 : ℝ) / (2 * |(1 : ℝ)|) - (5 : ℝ) / (2 * |(5 : ℝ)|) = 0 := by
  norm_num [abs_of_pos]

/-- Known answer: the radial Berry density at `m = 1`, `r = 0` vanishes. -/
example : diracConeRadialBerry 1 0 = 0 := by simp [diracConeRadialBerry]

end CoelestisTest.CondensedMatter
