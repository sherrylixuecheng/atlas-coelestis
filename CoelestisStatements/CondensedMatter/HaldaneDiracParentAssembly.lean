import CoelestisStatements.CondensedMatter.HaldaneDiracConeFlux
import Mathlib
set_option autoImplicit false
open Filter MeasureTheory Set intervalIntegral
open scoped Topology
namespace Coelestis.CondensedMatter
theorem haldane_dirac_parent_flux (m : ℝ) (hm : m ≠ 0) :
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, diracConeRadialBerry m r)
      atTop (𝓝 (m / (2 * |m|))) := by
  exact dirac_cone_total_flux m hm
end Coelestis.CondensedMatter
