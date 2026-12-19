import Coelestis.QuantumInformation.StabilizerSinglePauliReduction

/-! # A Y letter and the two-site Z reduction. -/
set_option autoImplicit false
namespace Coelestis.QuantumInformation

example : gkCircuitUpdate (gkDiagonalSite (0 : Fin 1) 2) (0, fun _ => 2) =
    (0, fun _ => 3) := by
  rw [gk_diagonal_site_update (0 : Fin 1) 0 (fun _ => (2 : Fin 4))]
  congr 1
  funext i
  fin_cases i
  simp

example : gkGateUpdate (.cnot (0 : Fin 2) 1 (by decide)) (0, fun _ => 3) =
    (0, Function.update (fun _ : Fin 2 => (3 : Fin 4)) 0 0) :=
  gk_clear_Z_control 0 1 (by decide) (fun _ => 3) 0 rfl rfl

end Coelestis.QuantumInformation
