import Coelestis.QuantumInformation.StabilizerBasisPreparation

set_option autoImplicit false
open Matrix
namespace Coelestis.QuantumInformation

example : (gkBasisPrep (fun _ : Fin 1 => 1)).length = 4 := by decide

example : gkCircuitMat (gkBasisPrep (fun _ : Fin 1 => 1)) * gkZeroCol 1 =
    Matrix.single (fun _ : Fin 1 => 1) 0 1 :=
  (gk_basis_preparation (fun _ : Fin 1 => 1)).1

end Coelestis.QuantumInformation
