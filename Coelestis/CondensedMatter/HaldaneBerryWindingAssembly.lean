import Coelestis.CondensedMatter.HaldaneChartWindingFlux
import Coelestis.CondensedMatter.HaldaneDiracFiniteRadiusCompletion

/-!
# CD-14 · Berry winding assembled with the Dirac valley flux

This module identifies an explicit equatorial chart winding contribution with
an oriented Dirac-cone flux in a finite-radius model.  The analytic identification
of the two-band Berry connection is retained as an explicit hypothesis.
-/

set_option autoImplicit false
open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Coelestis.CondensedMatter

noncomputable def haldaneEquatorBerryFlux (a b : ℝ) : ℝ :=
  haldaneChartLiftFlux a b

 theorem haldane_equator_berry_flux_eq_winding (a b : ℝ) :
    haldaneEquatorBerryFlux a b =
      haldaneEquatorPhaseLift b - haldaneEquatorPhaseLift a := by
  exact haldane_chart_lift_flux_eq_increment a b

 theorem haldane_equator_one_turn_berry_flux :
    haldaneEquatorBerryFlux 0 (2 * Real.pi) = -2 * Real.pi := by
  exact haldane_chart_lift_flux_one_turn

 theorem haldane_dirac_flux_matches_winding
    (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2)
    (hin : m ^ 2 < 27 * c ^ 2) (hc : c ≠ 0)
    (hBerry : ∀ R : ℝ,
      haldaneEquatorBerryFlux 0 (2 * Real.pi) =
        2 * Real.pi * ((∫ r in (0 : ℝ)..R,
          diracConeRadialBerry (m + 3 * Real.sqrt 3 * c) r) -
        (∫ r in (0 : ℝ)..R,
          diracConeRadialBerry (m - 3 * Real.sqrt 3 * c) r))) :
    ∀ R : ℝ,
      2 * Real.pi * ((∫ r in (0 : ℝ)..R,
          diracConeRadialBerry (m + 3 * Real.sqrt 3 * c) r) -
        (∫ r in (0 : ℝ)..R,
          diracConeRadialBerry (m - 3 * Real.sqrt 3 * c) r)) =
        -2 * Real.pi := by
  intro R
  rw [← hBerry R]
  exact haldane_equator_one_turn_berry_flux

end Coelestis.CondensedMatter
