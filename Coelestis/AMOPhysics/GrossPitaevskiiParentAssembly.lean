import Coelestis.AMOPhysics.GrossPitaevskiiDensityMix
import Coelestis.AMOPhysics.GrossPitaevskiiIntegratedGap
import Coelestis.AMOPhysics.GPPositiveStationaryMinimum
/- Human route: Gross (1961) and Lieb--Seiringer--Yngvason (2000).
   Catalogue citations `gross1961structure` and `lieb2000bosons` are retained. -/
set_option autoImplicit false
namespace Coelestis.AMOPhysics
theorem gp_parent_local_mix : _ := by
  exact gp_density_mix_strict_local_energy
theorem gp_parent_density_rigidity : _ := by
  exact gp_integrated_minimizer_density
theorem gp_parent_stationary_comparison : _ := by
  exact gp_positive_stationary_minimal_unique
end Coelestis.AMOPhysics
