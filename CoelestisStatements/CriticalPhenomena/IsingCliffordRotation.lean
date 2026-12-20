import CoelestisStatements.CriticalPhenomena.IsingCliffordGenerators

/-! CP-05 · A finite Clifford product relation for the Ising spin generators. -/
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

/-- The product of the two anticommuting Pauli generators squares to minus identity. -/
theorem ising_pauli_xz_square :
    (isingPauliX * isingPauliZ) * (isingPauliX * isingPauliZ) = -1 := by
  sorry

end Coelestis.CriticalPhenomena
