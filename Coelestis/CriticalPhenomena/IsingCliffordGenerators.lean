import Mathlib

/-! CP-05 · Finite Pauli generators for the Kaufman/Clifford route. -/
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

def isingPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def isingPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-! Proof module. -/
theorem ising_pauli_anticommutation :
    isingPauliX * isingPauliZ = -(isingPauliZ * isingPauliX) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [isingPauliX, isingPauliZ]

end Coelestis.CriticalPhenomena
