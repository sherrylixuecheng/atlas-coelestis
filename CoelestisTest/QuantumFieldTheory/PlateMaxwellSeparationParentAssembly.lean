import Coelestis.QuantumFieldTheory.PlateMaxwellSeparationParentAssembly
namespace Coelestis.QuantumFieldTheory
example : plateFourierCurl 1 (fun _ => ![0, 1, 0]) 0 = ![0, 0, Complex.I] := by
  ext i; fin_cases i <;> simp [plateFourierCurl]
end Coelestis.QuantumFieldTheory
