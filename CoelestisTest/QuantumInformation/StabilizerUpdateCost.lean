import Coelestis.QuantumInformation.StabilizerUpdateCost

set_option autoImplicit false
namespace Coelestis.QuantumInformation

/-- A Hadamard and a controlled-NOT cost two and three slots respectively on each row. -/
example (rows : Fin 3 → ZMod 4 × (Fin 2 → Fin 4)) :
    (gkCountedPropagation [.h 0, .cnot 0 1 (by decide)] rows).2 = 15 := by
  simp [gkCountedPropagation, gkGateQubits]

example (rows : Fin 2 → ZMod 4 × (Fin 1 → Fin 4)) :
    (gkCountedPropagation [.s 0] rows).1 0 = gkGateUpdate (.s 0) (rows 0) :=
  (gkCountedPropagation_spec [.s 0] rows).1 0

end Coelestis.QuantumInformation
