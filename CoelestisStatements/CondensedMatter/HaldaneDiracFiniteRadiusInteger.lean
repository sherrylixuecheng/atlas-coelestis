import CoelestisStatements.CondensedMatter.HaldaneTwoValleyHalfFlux

/-!
# CD-92 · Finite-radius two-valley Dirac flux integer assembly

This statement closes the continuum local calculation only.  For two massive
Dirac cones with opposite signed masses, the difference of the radial Berry
fluxes through a disk of radius `R` tends to the integer `1` as `R → ∞`.
The radius is the common isotropic momentum cutoff, the masses are nonzero,
and the radial gauge is the one fixed by `diracConeRadialBerry`.  No Bloch
lattice integral, global gauge, winding identification, or phase diagram is
asserted here.
-/

set_option autoImplicit false
open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Coelestis.CondensedMatter

/-- Opposite signed massive Dirac cones contribute one unit of oriented
continuum flux in the infinite-radius limit. -/
theorem haldane_finite_radius_dirac_integer
    (m₊ m₋ : ℝ) (h₊ : 0 < m₊) (h₋ : m₋ < 0) :
    Tendsto
      (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, diracConeRadialBerry m₊ r) -
          (∫ r in (0 : ℝ)..R, diracConeRadialBerry m₋ r))
      atTop (𝓝 (1 : ℝ)) := by
  sorry

end Coelestis.CondensedMatter
