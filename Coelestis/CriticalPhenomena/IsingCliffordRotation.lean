import Coelestis.CriticalPhenomena.IsingCliffordGenerators

/-! CP-05 · A finite Clifford product relation for the Ising spin generators. -/
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

/-! Proof module. -/
theorem ising_pauli_xz_square :
    (isingPauliX * isingPauliZ) * (isingPauliX * isingPauliZ) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [isingPauliX, isingPauliZ]

end Coelestis.CriticalPhenomena
