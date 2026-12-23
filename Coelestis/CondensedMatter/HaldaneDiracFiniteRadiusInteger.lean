import Coelestis.CondensedMatter.HaldaneTwoValleyHalfFlux

/-!
# CD-95 · Finite-radius two-valley Dirac flux integer assembly

For two massive Dirac cones with masses `mPlus > 0` and `mMinus < 0`, the
difference of the radial Berry-flux integrals
`∫₀ᴿ diracConeRadialBerry m r dr` of the two cones tends to `1` as the common
isotropic momentum cutoff `R → ∞`. The radial gauge and curvature convention
are those fixed by `diracConeRadialBerry` (CD-63).

Proof sketch: `dirac_two_valley_half_flux_limit` gives the limit
`m₁ / (2|m₁|) - m₂ / (2|m₂|)` for nonzero masses, and
`dirac_two_valley_opposite_mass_half_flux` evaluates it to `1` for opposite
signs.

This is a continuum local calculation only. It does not identify a lattice
Bloch integral, global gauge, winding number or Chern number, and does not
cover the Haldane lattice model or its phase diagram (in particular it makes
no statement about the sign convention of the lattice index). Catalogue: CD-95
(proposition CD-95.1).
-/

set_option autoImplicit false
open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Coelestis.CondensedMatter

/-- The finite-radius two-valley flux assembly follows from the two-valley
half-flux limit and the opposite-mass sign calculation. -/
theorem haldane_finite_radius_dirac_integer
    (mPlus mMinus : ℝ) (hPlus : 0 < mPlus) (hMinus : mMinus < 0) :
    Tendsto
      (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, diracConeRadialBerry mPlus r) -
          (∫ r in (0 : ℝ)..R, diracConeRadialBerry mMinus r))
      atTop (𝓝 (1 : ℝ)) := by
  have hlim := dirac_two_valley_half_flux_limit mPlus mMinus (ne_of_gt hPlus) (ne_of_lt hMinus)
  have hvalue := dirac_two_valley_opposite_mass_half_flux mPlus mMinus hPlus hMinus
  rw [hvalue] at hlim
  exact hlim

end Coelestis.CondensedMatter
