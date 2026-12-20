import CoelestisStatements.DefectsDiffusion.Electromigration
import Mathlib
set_option autoImplicit false
namespace Coelestis.DefectsDiffusion
theorem electromigration_net_flux_parent {c B Zstar e ρ j Ω σc σa L : ℝ}
    (hc : 0 < c) (hB : 0 < B) (hL : 0 < L) :
    netFlux c B Zstar e ρ j Ω σc σa L = 0 ↔ Zstar * e * ρ * j * L = Ω * (σc - σa) := by
  exact netFlux_eq_zero_iff hc hB hL
end Coelestis.DefectsDiffusion
