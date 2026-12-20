import Coelestis.DefectsDiffusion.Electromigration
set_option autoImplicit false
namespace Coelestis.DefectsDiffusion
/-- Human reference: the steady electromigration force balance underlying the
Blech criterion, https://doi.org/10.1016/0001-6160(77)90226-4. -/
theorem electromigration_net_flux_parent {c B Zstar e ρ j Ω σc σa L : ℝ}
    (hc : 0 < c) (hB : 0 < B) (hL : 0 < L) :
    netFlux c B Zstar e ρ j Ω σc σa L = 0 ↔ Zstar * e * ρ * j * L = Ω * (σc - σa) :=
  netFlux_eq_zero_iff hc hB hL
end Coelestis.DefectsDiffusion
