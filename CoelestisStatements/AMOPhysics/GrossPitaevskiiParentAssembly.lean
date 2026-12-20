import CoelestisStatements.AMOPhysics.GrossPitaevskiiDensityMix
import CoelestisStatements.AMOPhysics.GrossPitaevskiiIntegratedGap
import CoelestisStatements.AMOPhysics.GPPositiveStationaryMinimum
set_option autoImplicit false
namespace Coelestis.AMOPhysics
theorem gp_parent_local_mix : _ := by
  exact gp_density_mix_strict_local_energy
theorem gp_parent_density_rigidity : _ := by
  exact gp_integrated_minimizer_density
theorem gp_parent_stationary_comparison : _ := by
  exact gp_positive_stationary_minimal_unique
end Coelestis.AMOPhysics
