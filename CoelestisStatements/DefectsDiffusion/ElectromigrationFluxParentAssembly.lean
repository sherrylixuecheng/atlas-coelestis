import CoelestisStatements.DefectsDiffusion.Electromigration
import Mathlib
set_option autoImplicit false
namespace Coelestis.DefectsDiffusion
theorem electromigration_flux_parent_assembly {c B D k T Zstar e ρ j : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hEinstein : D = B * k * T) :
    emFlux c B Zstar e ρ j = c * (D / (k * T)) * (Zstar * e * ρ * j) := by
  exact emFlux_eq_huntingtonGrone hk hT hEinstein
end Coelestis.DefectsDiffusion
