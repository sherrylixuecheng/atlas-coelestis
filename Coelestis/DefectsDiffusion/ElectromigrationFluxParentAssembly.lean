import Coelestis.DefectsDiffusion.Electromigration
set_option autoImplicit false
namespace Coelestis.DefectsDiffusion
/-- Human reference: Huntington--Grone electromigration flux scaling,
Acta Metallurgica 1 (1953), 328, https://doi.org/10.1016/0001-6160(53)90031-4. -/
theorem electromigration_flux_parent_assembly {c B D k T Zstar e ρ j : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hEinstein : D = B * k * T) :
    emFlux c B Zstar e ρ j = c * (D / (k * T)) * (Zstar * e * ρ * j) :=
  emFlux_eq_huntingtonGrone hk hT hEinstein
end Coelestis.DefectsDiffusion
