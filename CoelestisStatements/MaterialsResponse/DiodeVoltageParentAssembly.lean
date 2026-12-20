import CoelestisStatements.MaterialsResponse.ShockleyQueisserDiode
import Mathlib
set_option autoImplicit false
namespace Coelestis.MaterialsResponse
theorem diode_voltage_parent_relations (generation dark v : ℝ)
    (hDark : 0 < dark) (hGeneration : 0 < generation) :
    let current := fun x : ℝ => generation - dark * (Real.exp x - 1)
    (current v = 0 ↔ v = Real.log (1 + generation / dark)) ∧
    (deriv (fun x => x * current x) v = 0 ↔
      (1 + v) * Real.exp v = 1 + generation / dark) := by
  exact radiative_diode_voltage_relations generation dark v hDark hGeneration
end Coelestis.MaterialsResponse
