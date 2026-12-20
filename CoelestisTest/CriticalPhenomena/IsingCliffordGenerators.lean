import Coelestis.CriticalPhenomena.IsingCliffordGenerators
namespace Coelestis.CriticalPhenomena
example : isingPauliX * isingPauliZ = -(isingPauliZ * isingPauliX) := by
  exact ising_pauli_anticommutation
end Coelestis.CriticalPhenomena
